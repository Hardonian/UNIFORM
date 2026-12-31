#![no_main]
use libfuzzer_sys::fuzz_target;
fuzz_target!(|text: &str| {
    let _ = uniform_scan::cert::verify_certificate_str(text);
});
