use eframe::egui::{self, CornerRadius, Key, RichText, Stroke, Vec2};

use crate::calc_core::{self, CalcResult};
use crate::theme;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
    Gcd,
    Percent,
}

impl Op {
    pub fn symbol(self) -> &'static str {
        match self {
            Op::Add => "+",
            Op::Sub => "−",
            Op::Mul => "×",
            Op::Div => "÷",
            Op::Mod => "mod",
            Op::Pow => "^",
            Op::Gcd => "gcd",
            Op::Percent => "% af",
        }
    }
}

#[derive(Debug, Clone)]
pub struct HistoryEntry {
    pub expr: String,
    pub value: i64,
}

pub struct CalcApp {
    pub input: String,
    pub fresh_entry: bool,
    pub acc: Option<i64>,
    pub pending_op: Option<Op>,
    pub expression_preview: String,
    pub error_msg: Option<String>,
    pub last_ans: i64,
    pub history: Vec<HistoryEntry>,
}

impl Default for CalcApp {
    fn default() -> Self {
        Self {
            input: "0".into(),
            fresh_entry: true,
            acc: None,
            pending_op: None,
            expression_preview: String::new(),
            error_msg: None,
            last_ans: 0,
            history: Vec::new(),
        }
    }
}

impl CalcApp {
    pub fn new(cc: &eframe::CreationContext<'_>) -> Self {
        theme::apply_theme(&cc.egui_ctx);
        Self::default()
    }

    fn current_i64(&self) -> Result<i64, String> {
        self.input
            .trim()
            .parse::<i64>()
            .map_err(|_| "FEJL: Tallet er uden for 64-bit heltal".into())
    }

    fn err_text(res: CalcResult) -> Option<String> {
        match res {
            CalcResult::Ok(_) => None,
            CalcResult::ErrOverflow => Some("FEJL: Overflow (tallet blev for stort)".into()),
            CalcResult::ErrDivZero => Some("FEJL: Kan ikke dividere med 0".into()),
            CalcResult::ErrDomain => Some("FEJL: Ugyldigt input (fx negativt tal)".into()),
        }
    }

    fn record_result(&mut self, expr: String, res: CalcResult) {
        match res {
            CalcResult::Ok(v) => {
                self.input = v.to_string();
                self.last_ans = v;
                self.error_msg = None;
                self.expression_preview = format!("{} =", expr);
                self.fresh_entry = true;
                self.history.push(HistoryEntry { expr, value: v });
                if self.history.len() > 16 {
                    self.history.remove(0);
                }
            }
            other => {
                self.error_msg = Self::err_text(other);
                self.expression_preview = expr;
                self.fresh_entry = true;
            }
        }
    }

    pub fn push_digit(&mut self, d: char) {
        self.error_msg = None;
        if self.fresh_entry || self.input == "0" {
            self.input = d.to_string();
            self.fresh_entry = false;
        } else if self.input.len() < 18 {
            self.input.push(d);
        }
    }

    pub fn toggle_sign(&mut self) {
        self.error_msg = None;
        if self.input == "0" {
            return;
        }
        if let Some(rest) = self.input.strip_prefix('-') {
            self.input = rest.to_string();
        } else {
            self.input.insert(0, '-');
        }
        self.fresh_entry = false;
    }

    pub fn backspace(&mut self) {
        self.error_msg = None;
        if self.fresh_entry {
            self.input = "0".into();
            return;
        }
        self.input.pop();
        if self.input.is_empty() || self.input == "-" {
            self.input = "0".into();
            self.fresh_entry = true;
        }
    }

    pub fn clear_entry(&mut self) {
        self.input = "0".into();
        self.error_msg = None;
        self.fresh_entry = true;
    }

    pub fn clear_all(&mut self) {
        self.input = "0".into();
        self.acc = None;
        self.pending_op = None;
        self.expression_preview.clear();
        self.error_msg = None;
        self.fresh_entry = true;
    }

    pub fn recall_ans(&mut self) {
        self.input = self.last_ans.to_string();
        self.error_msg = None;
        self.fresh_entry = false;
    }

    pub fn set_op(&mut self, op: Op) {
        if self.pending_op.is_some() && !self.fresh_entry {
            self.evaluate_equals();
        }
        match self.current_i64() {
            Ok(v) => {
                self.acc = Some(v);
                self.pending_op = Some(op);
                self.expression_preview = format!("{} {}", v, op.symbol());
                self.fresh_entry = true;
                self.error_msg = None;
            }
            Err(e) => self.error_msg = Some(e),
        }
    }

    pub fn evaluate_binary(&mut self, op: Op, a: i64, b: i64) {
        let (expr, res) = match op {
            Op::Add => (format!("{} + {}", a, b), calc_core::safe_add(a, b)),
            Op::Sub => (format!("{} − {}", a, b), calc_core::safe_sub(a, b)),
            Op::Mul => (format!("{} × {}", a, b), calc_core::safe_mul(a, b)),
            Op::Div => (format!("{} ÷ {}", a, b), calc_core::safe_div(a, b)),
            Op::Mod => (format!("{} mod {}", a, b), calc_core::safe_mod(a, b)),
            Op::Pow => (format!("{} ^ {}", a, b), calc_core::safe_pow(a, b)),
            Op::Gcd => (format!("gcd({}, {})", a, b), calc_core::safe_gcd(a, b)),
            Op::Percent => (format!("{}% af {}", b, a), calc_core::safe_percent(a, b)),
        };
        self.record_result(expr, res);
    }

    pub fn evaluate_equals(&mut self) {
        let (Some(a), Some(op)) = (self.acc, self.pending_op) else {
            return;
        };
        let b = match self.current_i64() {
            Ok(v) => v,
            Err(e) => {
                self.error_msg = Some(e);
                return;
            }
        };
        self.acc = None;
        self.pending_op = None;
        self.evaluate_binary(op, a, b);
    }

    pub fn apply_sqrt(&mut self) {
        match self.current_i64() {
            Ok(n) => {
                let res = calc_core::safe_isqrt(n);
                self.record_result(format!("√({})", n), res);
            }
            Err(e) => self.error_msg = Some(e),
        }
    }

    pub fn apply_fact(&mut self) {
        match self.current_i64() {
            Ok(n) => {
                let res = calc_core::safe_fact(n);
                self.record_result(format!("{}!", n), res);
            }
            Err(e) => self.error_msg = Some(e),
        }
    }

    pub fn run_sample_batch(&mut self) {
        self.clear_all();
        self.evaluate_binary(Op::Add, 15, 27);
        self.evaluate_binary(Op::Pow, 2, 10);
        self.input = "144".into();
        self.apply_sqrt();
        self.input = "10".into();
        self.apply_fact();
        self.evaluate_binary(Op::Gcd, 48, 18);
        self.evaluate_binary(Op::Percent, 200, 25);
    }

    pub fn compute_stats(&self) -> Option<(usize, i64, i64, CalcResult, CalcResult)> {
        let n = self.history.len();
        if n == 0 || n > 16 {
            return None;
        }
        let vals: Vec<i64> = self.history.iter().map(|h| h.value).collect();
        let mn = calc_core::stats_min(&vals, n);
        let mx = calc_core::stats_max(&vals, n);
        let sum = calc_core::stats_sum(&vals, n);
        let avg = calc_core::stats_avg(&vals, n);
        Some((n, mn, mx, sum, avg))
    }

    fn handle_keyboard(&mut self, ctx: &egui::Context) {
        let events = ctx.input(|i| i.events.clone());
        for ev in events {
            match ev {
                egui::Event::Text(text) => {
                    for ch in text.chars() {
                        match ch {
                            '0'..='9' => self.push_digit(ch),
                            '+' => self.set_op(Op::Add),
                            '-' => self.set_op(Op::Sub),
                            '*' => self.set_op(Op::Mul),
                            '/' => self.set_op(Op::Div),
                            '%' => self.set_op(Op::Mod),
                            '^' => self.set_op(Op::Pow),
                            '=' => self.evaluate_equals(),
                            '!' => self.apply_fact(),
                            _ => {}
                        }
                    }
                }
                egui::Event::Key { key, pressed: true, .. } => match key {
                    Key::Enter => self.evaluate_equals(),
                    Key::Backspace => self.backspace(),
                    Key::Escape => self.clear_all(),
                    _ => {}
                },
                _ => {}
            }
        }
    }

    fn render_header(&self, ui: &mut egui::Ui) {
        ui.horizontal(|ui| {
            ui.label(
                RichText::new("Fang Verificeret Lommeregner")
                    .color(theme::TEXT_PRIMARY)
                    .strong()
                    .size(20.0),
            );
            ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
                let badge = egui::Frame::new()
                    .fill(theme::BADGE_BG)
                    .stroke(Stroke::new(1.0_f32, theme::KEY_EQUALS))
                    .corner_radius(CornerRadius::same(20))
                    .inner_margin(egui::Margin::symmetric(12, 5));
                badge
                    .show(ui, |ui| {
                        ui.label(
                            RichText::new(format!(
                                "✓ Verificeret: {}/{} beviser",
                                calc_core::VERIFIED_VC_COUNT,
                                calc_core::VERIFIED_TOTAL_VCS
                            ))
                            .color(theme::BADGE_TEXT)
                            .strong()
                            .size(12.5),
                        );
                    })
                    .response
                    .on_hover_text(format!(
                        "Alle regnefunktioner er matematisk bevist af Fang ved kompilering ({} ms).\nIngen brugerinput kan give overflow, division med 0 eller uendelige løkker.",
                        calc_core::VERIFIED_ELAPSED_MS
                    ));
            });
        });
    }

    fn render_calculator(&mut self, ui: &mut egui::Ui) {
        // Recessed display well
        theme::display_frame().show(ui, |ui| {
            ui.set_min_width(ui.available_width());
            ui.with_layout(egui::Layout::top_down(egui::Align::Max), |ui| {
                let preview = if self.expression_preview.is_empty() {
                    " "
                } else {
                    &self.expression_preview
                };
                ui.label(
                    RichText::new(preview)
                        .color(theme::TEXT_MUTED)
                        .monospace()
                        .size(14.0),
                );
                ui.add_space(4.0);
                ui.label(
                    RichText::new(&self.input)
                        .color(theme::TEXT_PRIMARY)
                        .monospace()
                        .strong()
                        .size(34.0),
                );
            });
            if let Some(err) = &self.error_msg {
                ui.add_space(8.0);
                egui::Frame::new()
                    .fill(theme::ERROR_BG)
                    .stroke(Stroke::new(1.0_f32, theme::KEY_DANGER))
                    .corner_radius(CornerRadius::same(8))
                    .inner_margin(egui::Margin::symmetric(10, 5))
                    .show(ui, |ui| {
                        ui.label(RichText::new(err).color(theme::ERROR_TEXT).size(12.5));
                    });
            }
        });

        ui.add_space(10.0);

        let gap = 8.0;
        let total_w = ui.available_width();

        // Scientific function row (7 compact keys)
        let sci_w = ((total_w - gap * 6.0) / 7.0).max(40.0);
        let sci_sz = Vec2::new(sci_w, 38.0);
        ui.horizontal(|ui| {
            if theme::calc_button(ui, "xʸ", theme::KEY_SCI, theme::KEY_SCI_HOVER, theme::TEXT_PRIMARY, sci_sz, 14.0).clicked() {
                self.set_op(Op::Pow);
            }
            if theme::calc_button(ui, "√x", theme::KEY_SCI, theme::KEY_SCI_HOVER, theme::TEXT_PRIMARY, sci_sz, 14.0).clicked() {
                self.apply_sqrt();
            }
            if theme::calc_button(ui, "n!", theme::KEY_SCI, theme::KEY_SCI_HOVER, theme::TEXT_PRIMARY, sci_sz, 14.0).clicked() {
                self.apply_fact();
            }
            if theme::calc_button(ui, "gcd", theme::KEY_SCI, theme::KEY_SCI_HOVER, theme::TEXT_PRIMARY, sci_sz, 13.0).clicked() {
                self.set_op(Op::Gcd);
            }
            if theme::calc_button(ui, "mod", theme::KEY_SCI, theme::KEY_SCI_HOVER, theme::TEXT_PRIMARY, sci_sz, 13.0).clicked() {
                self.set_op(Op::Mod);
            }
            if theme::calc_button(ui, "%", theme::KEY_SCI, theme::KEY_SCI_HOVER, theme::TEXT_PRIMARY, sci_sz, 14.0).clicked() {
                self.set_op(Op::Percent);
            }
            if theme::calc_button(ui, "±", theme::KEY_SCI, theme::KEY_SCI_HOVER, theme::TEXT_PRIMARY, sci_sz, 15.0).clicked() {
                self.toggle_sign();
            }
        });

        let kw = ((total_w - gap * 3.0) / 4.0).max(52.0);
        let kh = 54.0;
        let ksz = Vec2::new(kw, kh);

        // Row 1: C, CE, ⌫, ÷
        ui.horizontal(|ui| {
            if theme::calc_button(ui, "C", theme::KEY_DANGER, theme::KEY_DANGER_HOVER, theme::TEXT_PRIMARY, ksz, 17.0).clicked() {
                self.clear_all();
            }
            if theme::calc_button(ui, "CE", theme::KEY_DIGIT, theme::KEY_DIGIT_HOVER, theme::TEXT_PRIMARY, ksz, 16.0).clicked() {
                self.clear_entry();
            }
            if theme::calc_button(ui, "⌫", theme::KEY_DIGIT, theme::KEY_DIGIT_HOVER, theme::TEXT_PRIMARY, ksz, 18.0).clicked() {
                self.backspace();
            }
            if theme::calc_button(ui, "÷", theme::KEY_OPERATOR, theme::KEY_OPERATOR_HOVER, theme::TEXT_PRIMARY, ksz, 22.0).clicked() {
                self.set_op(Op::Div);
            }
        });

        // Rows 2-4
        let digit_rows = [
            ([('7', '7'), ('8', '8'), ('9', '9')], "×", Op::Mul),
            ([('4', '4'), ('5', '5'), ('6', '6')], "−", Op::Sub),
            ([('1', '1'), ('2', '2'), ('3', '3')], "+", Op::Add),
        ];
        for (digits, op_lbl, op) in digit_rows {
            ui.horizontal(|ui| {
                for (d, _) in digits {
                    let s = d.to_string();
                    if theme::calc_button(ui, &s, theme::KEY_DIGIT, theme::KEY_DIGIT_HOVER, theme::TEXT_PRIMARY, ksz, 19.0).clicked() {
                        self.push_digit(d);
                    }
                }
                if theme::calc_button(ui, op_lbl, theme::KEY_OPERATOR, theme::KEY_OPERATOR_HOVER, theme::TEXT_PRIMARY, ksz, 22.0).clicked() {
                    self.set_op(op);
                }
            });
        }

        // Row 5: 0 (double-wide), Ans, =
        ui.horizontal(|ui| {
            let zero_sz = Vec2::new(kw * 2.0 + gap, kh);
            if theme::calc_button(ui, "0", theme::KEY_DIGIT, theme::KEY_DIGIT_HOVER, theme::TEXT_PRIMARY, zero_sz, 19.0).clicked() {
                self.push_digit('0');
            }
            if theme::calc_button(ui, "Ans", theme::KEY_DIGIT, theme::KEY_DIGIT_HOVER, theme::TEXT_MUTED, ksz, 15.0).clicked() {
                self.recall_ans();
            }
            if theme::calc_button(ui, "=", theme::KEY_EQUALS, theme::KEY_EQUALS_HOVER, theme::TEXT_PRIMARY, ksz, 22.0).clicked() {
                self.evaluate_equals();
            }
        });
    }

    fn render_sidebar(&mut self, ui: &mut egui::Ui) {
        // Live verified statistics card
        theme::card_frame().show(ui, |ui| {
            ui.set_min_width(ui.available_width());
            ui.label(
                RichText::new("Statistik (verificeret)")
                    .color(theme::TEXT_PRIMARY)
                    .strong()
                    .size(15.0),
            );
            ui.add_space(6.0);
            if let Some((n, mn, mx, sum, avg)) = self.compute_stats() {
                let fmt_res = |r: CalcResult| match r {
                    CalcResult::Ok(v) => v.to_string(),
                    CalcResult::ErrOverflow => "Overflow".into(),
                    CalcResult::ErrDivZero => "Div/0".into(),
                    CalcResult::ErrDomain => "Fejl".into(),
                };
                theme::stat_row(ui, "Antal (maks 16)", &n.to_string());
                theme::stat_row(ui, "Minimum", &mn.to_string());
                theme::stat_row(ui, "Maksimum", &mx.to_string());
                theme::stat_row(ui, "Sum", &fmt_res(sum));
                theme::stat_row(ui, "Gennemsnit", &fmt_res(avg));
            } else {
                ui.label(
                    RichText::new("Lav en beregning for at se statistik.")
                        .color(theme::TEXT_MUTED)
                        .size(13.0),
                );
            }
        });

        ui.add_space(10.0);

        // History card
        theme::card_frame().show(ui, |ui| {
            ui.set_min_width(ui.available_width());
            ui.horizontal(|ui| {
                ui.label(
                    RichText::new("Historik")
                        .color(theme::TEXT_PRIMARY)
                        .strong()
                        .size(15.0),
                );
                ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
                    if ui.small_button("Ryd").clicked() {
                        self.history.clear();
                    }
                    if ui.small_button("Kør eksempel").clicked() {
                        self.run_sample_batch();
                    }
                });
            });
            ui.add_space(6.0);
            let mut picked: Option<i64> = None;
            egui::ScrollArea::vertical()
                .max_height(245.0)
                .show(ui, |ui| {
                    if self.history.is_empty() {
                        ui.label(
                            RichText::new("Ingen beregninger endnu.")
                                .color(theme::TEXT_MUTED)
                                .size(13.0),
                        );
                    } else {
                        for entry in self.history.iter().rev() {
                            let label = format!("{} = {}", entry.expr, entry.value);
                            if ui
                                .selectable_label(false, RichText::new(label).monospace().size(13.0))
                                .clicked()
                            {
                                picked = Some(entry.value);
                            }
                        }
                    }
                });
            if let Some(v) = picked {
                self.input = v.to_string();
                self.error_msg = None;
                self.fresh_entry = false;
            }
        });
    }
}

impl eframe::App for CalcApp {
    fn update(&mut self, ctx: &egui::Context, _frame: &mut eframe::Frame) {
        self.handle_keyboard(ctx);

        egui::TopBottomPanel::top("header")
            .frame(
                egui::Frame::new()
                    .fill(theme::BG_BASE)
                    .inner_margin(egui::Margin::symmetric(16, 12)),
            )
            .show(ctx, |ui| {
                self.render_header(ui);
            });

        egui::CentralPanel::default()
            .frame(
                egui::Frame::new()
                    .fill(theme::BG_BASE)
                    .inner_margin(egui::Margin::symmetric(16, 8)),
            )
            .show(ctx, |ui| {
                let avail = ui.available_width();
                let left_w = (avail * 0.60).max(360.0);
                let right_w = (avail - left_w - 14.0).max(200.0);
                ui.horizontal_top(|ui| {
                    ui.allocate_ui_with_layout(
                        Vec2::new(left_w, ui.available_height()),
                        egui::Layout::top_down(egui::Align::Min),
                        |ui| self.render_calculator(ui),
                    );
                    ui.add_space(6.0);
                    ui.allocate_ui_with_layout(
                        Vec2::new(right_w, ui.available_height()),
                        egui::Layout::top_down(egui::Align::Min),
                        |ui| self.render_sidebar(ui),
                    );
                });
            });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gui_ops_call_fang_verified_core() {
        let mut app = CalcApp::default();

        app.evaluate_binary(Op::Add, 15, 27);
        assert_eq!(app.input, "42");

        app.evaluate_binary(Op::Div, 10, 0);
        assert_eq!(
            app.error_msg.as_deref(),
            Some("FEJL: Kan ikke dividere med 0")
        );

        app.input = "144".into();
        app.apply_sqrt();
        assert_eq!(app.input, "12");

        app.input = "10".into();
        app.apply_fact();
        assert_eq!(app.input, "3628800");

        app.evaluate_binary(Op::Gcd, 48, 18);
        assert_eq!(app.input, "6");

        app.evaluate_binary(Op::Pow, 2, 10);
        assert_eq!(app.input, "1024");

        app.evaluate_binary(Op::Percent, 200, 25);
        assert_eq!(app.input, "50");

        let (n, mn, mx, sum, avg) = app.compute_stats().unwrap();
        assert_eq!(n, 6);
        assert_eq!(mn, 6);
        assert_eq!(mx, 3628800);
        assert_eq!(sum, CalcResult::Ok(3629934));
        assert_eq!(avg, CalcResult::Ok(604989));
    }

    #[test]
    fn proof_count_is_positive() {
        assert!(calc_core::VERIFIED_VC_COUNT > 50);
    }
}
