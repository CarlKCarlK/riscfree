//! Run the verified routines' test cases on the ESP32-C3 and print the results
//! over the USB serial port.

#![no_std]
#![no_main]

use core::{arch::global_asm, hint::spin_loop, panic::PanicInfo};
use esp_println::println;

#[path = "../../cases/add_wrapping.rs"]
mod add_wrapping;

esp_bootloader_esp_idf::esp_app_desc!();

global_asm!(include_str!("watchdog.S"));

unsafe extern "C" {
    fn stop_boot_watchdogs();
}

#[esp_hal::main]
fn main() -> ! {
    // SAFETY: This firmware owns the RTC watchdogs and runs without interrupts.
    unsafe { stop_boot_watchdogs() };
    add_wrapping::run(|line| println!("{line}"));
    idle()
}

#[panic_handler]
fn panic(info: &PanicInfo<'_>) -> ! {
    println!("FAIL: {info}");
    idle()
}

fn idle() -> ! {
    loop {
        // Keep the CPU in a busy loop forever. This hint does not put it to sleep.
        spin_loop();
    }
}
