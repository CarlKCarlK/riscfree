#![no_std]
#![no_main]

use core::{hint::spin_loop, panic::PanicInfo};

use esp_hal::{
    gpio::{Level, Output, OutputConfig},
    time::{Duration, Instant},
};
use esp_println::println;

esp_bootloader_esp_idf::esp_app_desc!();

#[esp_hal::main]
fn main() -> ! {
    let peripherals = esp_hal::init(esp_hal::Config::default());
    // The XIAO ESP32-C3 routes D10 to GPIO10.
    let mut led = Output::new(peripherals.GPIO10, Level::Low, OutputConfig::default());

    println!("XIAO ESP32-C3 blinky");
    loop {
        led.set_high();
        println!("D10 high");
        wait_one_second();
        led.set_low();
        println!("D10 low");
        wait_one_second();
    }
}

fn wait_one_second() {
    let start = Instant::now();
    while start.elapsed() < Duration::from_secs(1) {
        spin_loop();
    }
}

#[panic_handler]
fn panic(info: &PanicInfo<'_>) -> ! {
    println!("{info}");
    loop {
        spin_loop();
    }
}
