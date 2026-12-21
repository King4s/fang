use fang::prover::SolverMode;
use fang::{check_source, run_interpreted, verify_program};

#[test]
fn stage6_min_heap_priority_queue_sorts_cleanly() {
    let src = r#"
struct PopRes {
    val: i64,
    heap: Vec<i64>,
}

#[total]
pub fn is_min_heap(buf: &[i64]) -> bool
    requires { buf.len() <= 10000 }
{
    if buf.len() < 2 {
        return true;
    }
    let mut i: usize = 1;
    while i < buf.len()
        invariant { i >= 1 && i <= buf.len() }
        decreases { buf.len() - i }
    {
        let parent = (i - 1) / 2;
        if buf[parent] > buf[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

#[total]
pub fn heap_push(input: Vec<i64>, val: i64) -> Vec<i64>
    requires { input.len() <= 10000 }
    ensures { result.len() == input.len() + 1 }
{
    let mut h = input;
    h.push(val);
    let mut i: usize = h.len() - 1;
    while i > 0
        invariant { i < h.len() && h.len() == input.len() + 1 }
        decreases { i }
    {
        let parent = (i - 1) / 2;
        if h[parent] > h[i] {
            let tmp = h[parent];
            h[parent] = h[i];
            h[i] = tmp;
            i = parent;
        } else {
            return h;
        }
    }
    h
}

#[total]
pub fn heap_pop_min(input: Vec<i64>) -> PopRes
    requires { input.len() > 0 && input.len() <= 10000 }
    ensures { result.heap.len() == input.len() - 1 }
{
    let mut h = input;
    let min_val = h[0];
    let last = h.pop();
    if h.len() > 0 {
        h[0] = last;
        let mut i: usize = 0;
        let mut fuel: usize = h.len();
        while fuel > 0
            invariant { i < h.len() && h.len() == input.len() - 1 }
            decreases { fuel }
        {
            fuel = fuel - 1;
            let left = i * 2 + 1;
            let right = i * 2 + 2;
            let mut smallest = i;
            if left < h.len() && h[left] < h[smallest] {
                smallest = left;
            }
            if right < h.len() && h[right] < h[smallest] {
                smallest = right;
            }
            if smallest == i {
                return PopRes { val: min_val, heap: h };
            }
            let tmp = h[i];
            h[i] = h[smallest];
            h[smallest] = tmp;
            i = smallest;
        }
    }
    PopRes { val: min_val, heap: h }
}

fn main() {
    let vals: [i64; 8] = [42, 7, 19, 3, 99, 1, 15, 7];
    let mut h: Vec<i64> = vec_new();
    let mut all_ok = true;
    let mut i: usize = 0;
    while i < 8
        invariant { i <= 8 && h.len() == i }
        decreases { 8 - i }
    {
        h = heap_push(h, vals[i]);
        if !is_min_heap(h) {
            all_ok = false;
        }
        i = i + 1;
    }
    println(all_ok);
    let mut j: usize = 0;
    while j < 8
        invariant { j <= 8 && h.len() + j == 8 }
        decreases { 8 - j }
    {
        let pr = heap_pop_min(h);
        println(pr.val);
        h = pr.heap;
        j = j + 1;
    }
}
"#;
    let checked = check_source(src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "Min-heap verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = run_interpreted(src).unwrap();
    assert_eq!(out, vec!["true", "1", "3", "7", "7", "15", "19", "42", "99"]);
}
