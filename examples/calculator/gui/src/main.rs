#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]

#[allow(
    unused_unsafe,
    dead_code,
    unused_variables,
    unused_mut,
    non_snake_case,
    unused_parens
)]
pub mod calc_core {
    include!(concat!(env!("OUT_DIR"), "/calc_verified.rs"));
}

mod app;
mod theme;

fn main() -> eframe::Result<()> {
    let options = eframe::NativeOptions {
        viewport: eframe::egui::ViewportBuilder::default()
            .with_title("Fang Verificeret Lommeregner")
            .with_inner_size([780.0, 560.0])
            .with_min_inner_size([640.0, 480.0]),
        ..Default::default()
    };

    eframe::run_native(
        "Fang Verificeret Lommeregner",
        options,
        Box::new(|cc| Ok(Box::new(app::CalcApp::new(cc)))),
    )
}
