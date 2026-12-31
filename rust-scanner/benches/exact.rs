use criterion::{Criterion, Throughput, black_box, criterion_group, criterion_main};

use uniform_scan::{cert, exact_rat::BigRat as Q, sturm};
fn bench(c: &mut Criterion) {
    let p = sturm::QPoly::new(vec![Q::from_i64(-2), Q::zero(), Q::one()]);
    c.bench_function("isolate sqrt2", |b| {
        b.iter(|| sturm::certify_sturm_interval(black_box(&p), &Q::one(), &Q::from_i64(2)).unwrap())
    });
    let mut g = c.benchmark_group("throughput");
    g.throughput(Throughput::Elements(101));
    g.bench_function("rational grid", |b| {
        b.iter(|| uniform_scan::rational_grid(&p, 100).unwrap())
    });
    g.throughput(Throughput::Elements(1));
    g.bench_function("verify", |b| {
        b.iter(|| {
            assert!(
                cert::verify_certificate_str(black_box(include_str!(
                    "../../certificates/two_player_absorbing_witness.cert.json"
                )))
                .ok
            )
        })
    });
    g.finish();
}
criterion_group!(benches, bench);
criterion_main!(benches);
