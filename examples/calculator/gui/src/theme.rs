use eframe::egui::{self, Color32, CornerRadius, FontId, RichText, Stroke, Vec2};

// Dark slate palette with vivid, high-contrast functional accents
pub const BG_BASE: Color32 = Color32::from_rgb(15, 18, 24); // #0F1218
pub const BG_CARD: Color32 = Color32::from_rgb(24, 29, 39); // #181D27
pub const BG_DISPLAY: Color32 = Color32::from_rgb(17, 21, 30); // #11151E
pub const BORDER_SUBTLE: Color32 = Color32::from_rgb(44, 52, 68);

pub const TEXT_PRIMARY: Color32 = Color32::from_rgb(241, 245, 249);
pub const TEXT_MUTED: Color32 = Color32::from_rgb(148, 163, 184);

pub const KEY_DIGIT: Color32 = Color32::from_rgb(36, 43, 56); // #242B38
pub const KEY_DIGIT_HOVER: Color32 = Color32::from_rgb(49, 58, 76);

pub const KEY_OPERATOR: Color32 = Color32::from_rgb(217, 119, 6); // #D97706
pub const KEY_OPERATOR_HOVER: Color32 = Color32::from_rgb(245, 158, 11);

pub const KEY_SCI: Color32 = Color32::from_rgb(67, 56, 202); // #4338CA
pub const KEY_SCI_HOVER: Color32 = Color32::from_rgb(79, 70, 229);

pub const KEY_EQUALS: Color32 = Color32::from_rgb(5, 150, 105); // #059669
pub const KEY_EQUALS_HOVER: Color32 = Color32::from_rgb(16, 185, 129);

pub const KEY_DANGER: Color32 = Color32::from_rgb(220, 38, 38); // #DC2626
pub const KEY_DANGER_HOVER: Color32 = Color32::from_rgb(239, 68, 68);

pub const BADGE_BG: Color32 = Color32::from_rgb(6, 78, 59);
pub const BADGE_TEXT: Color32 = Color32::from_rgb(110, 231, 183);

pub const ERROR_BG: Color32 = Color32::from_rgb(69, 10, 10);
pub const ERROR_TEXT: Color32 = Color32::from_rgb(252, 165, 165);

pub fn apply_theme(ctx: &egui::Context) {
    let mut visuals = egui::Visuals::dark();
    visuals.window_fill = BG_BASE;
    visuals.panel_fill = BG_BASE;
    visuals.extreme_bg_color = BG_DISPLAY;
    visuals.faint_bg_color = BG_CARD;
    visuals.widgets.noninteractive.bg_fill = BG_CARD;
    visuals.widgets.noninteractive.bg_stroke = Stroke::new(1.0_f32, BORDER_SUBTLE);
    visuals.widgets.noninteractive.corner_radius = CornerRadius::same(10);
    visuals.widgets.inactive.corner_radius = CornerRadius::same(10);
    visuals.widgets.hovered.corner_radius = CornerRadius::same(10);
    visuals.widgets.active.corner_radius = CornerRadius::same(10);
    ctx.set_visuals(visuals);

    let mut style = (*ctx.style()).clone();
    style.spacing.item_spacing = Vec2::new(8.0, 8.0);
    style.spacing.button_padding = Vec2::new(10.0, 8.0);
    ctx.set_style(style);
}

pub fn calc_button(
    ui: &mut egui::Ui,
    label: &str,
    bg: Color32,
    hover_bg: Color32,
    text_color: Color32,
    size: Vec2,
    font_size: f32,
) -> egui::Response {
    let (rect, response) = ui.allocate_exact_size(size, egui::Sense::click());
    if ui.is_rect_visible(rect) {
        let fill = if response.is_pointer_button_down_on() {
            bg.gamma_multiply(0.85)
        } else if response.hovered() {
            hover_bg
        } else {
            bg
        };
        let stroke = if response.hovered() {
            Stroke::new(1.0_f32, Color32::from_white_alpha(60))
        } else {
            Stroke::new(1.0_f32, Color32::from_white_alpha(18))
        };
        ui.painter()
            .rect(rect, CornerRadius::same(10), fill, stroke, egui::StrokeKind::Inside);
        ui.painter().text(
            rect.center(),
            egui::Align2::CENTER_CENTER,
            label,
            FontId::proportional(font_size),
            text_color,
        );
    }
    response.on_hover_cursor(egui::CursorIcon::PointingHand)
}

pub fn card_frame() -> egui::Frame {
    egui::Frame::new()
        .fill(BG_CARD)
        .stroke(Stroke::new(1.0_f32, BORDER_SUBTLE))
        .corner_radius(CornerRadius::same(12))
        .inner_margin(egui::Margin::same(14))
}

pub fn display_frame() -> egui::Frame {
    egui::Frame::new()
        .fill(BG_DISPLAY)
        .stroke(Stroke::new(1.0_f32, BORDER_SUBTLE))
        .corner_radius(CornerRadius::same(12))
        .inner_margin(egui::Margin::same(16))
}

pub fn stat_row(ui: &mut egui::Ui, label: &str, value: &str) {
    ui.horizontal(|ui| {
        ui.label(RichText::new(label).color(TEXT_MUTED).size(13.5));
        ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
            ui.label(
                RichText::new(value)
                    .color(TEXT_PRIMARY)
                    .monospace()
                    .strong()
                    .size(14.0),
            );
        });
    });
}
