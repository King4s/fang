use fang::prover::SolverMode;
use fang::{check_source, run_interpreted, verify_program};

#[test]
fn stage7_mini_bytecode_stack_vm() {
    let src = r#"
// Opcodes: 0=HALT, 1=PUSH(imm), 2=ADD, 3=SUB, 4=DUP, 5=SWAP, 6=JMP(target), 7=JZ(target)
enum VmRes {
    Ok(i64),
    Err(u8),
}

#[total]
pub fn run_vm(code: &[i64], max_fuel: usize) -> VmRes
    requires { code.len() <= 4096 && max_fuel <= 100000 }
{
    let mut stack: [i64; 64] = [0; 64];
    let mut sp: usize = 0;
    let mut pc: usize = 0;
    let mut fuel: usize = max_fuel;

    while fuel > 0
        invariant { sp <= 64 && pc <= code.len() }
        decreases { fuel }
    {
        fuel = fuel - 1;
        if pc >= code.len() {
            return VmRes::Err(1);
        }
        let op = code[pc];
        if op == 0 {
            if sp == 0 {
                return VmRes::Err(2);
            }
            return VmRes::Ok(stack[sp - 1]);
        } else if op == 1 {
            if code.len() - pc < 2 {
                return VmRes::Err(3);
            }
            if sp >= 64 {
                return VmRes::Err(4);
            }
            stack[sp] = code[pc + 1];
            sp = sp + 1;
            pc = pc + 2;
        } else if op == 2 {
            if sp < 2 {
                return VmRes::Err(5);
            }
            let a = stack[sp - 2];
            let b = stack[sp - 1];
            if a < -1000000000000 || a > 1000000000000 || b < -1000000000000 || b > 1000000000000 {
                return VmRes::Err(6);
            }
            stack[sp - 2] = a + b;
            sp = sp - 1;
            pc = pc + 1;
        } else if op == 3 {
            if sp < 2 {
                return VmRes::Err(7);
            }
            let a = stack[sp - 2];
            let b = stack[sp - 1];
            if a < -1000000000000 || a > 1000000000000 || b < -1000000000000 || b > 1000000000000 {
                return VmRes::Err(8);
            }
            stack[sp - 2] = a - b;
            sp = sp - 1;
            pc = pc + 1;
        } else if op == 4 {
            if sp == 0 || sp >= 64 {
                return VmRes::Err(9);
            }
            stack[sp] = stack[sp - 1];
            sp = sp + 1;
            pc = pc + 1;
        } else if op == 5 {
            if sp < 2 {
                return VmRes::Err(10);
            }
            let t = stack[sp - 1];
            stack[sp - 1] = stack[sp - 2];
            stack[sp - 2] = t;
            pc = pc + 1;
        } else if op == 6 {
            if code.len() - pc < 2 {
                return VmRes::Err(11);
            }
            let tgt = code[pc + 1];
            if tgt < 0 || (tgt as usize) >= code.len() {
                return VmRes::Err(12);
            }
            pc = tgt as usize;
        } else if op == 7 {
            if code.len() - pc < 2 || sp == 0 {
                return VmRes::Err(13);
            }
            let top = stack[sp - 1];
            sp = sp - 1;
            if top == 0 {
                let tgt = code[pc + 1];
                if tgt < 0 || (tgt as usize) >= code.len() {
                    return VmRes::Err(14);
                }
                pc = tgt as usize;
            } else {
                pc = pc + 2;
            }
        } else {
            return VmRes::Err(15);
        }
    }
    VmRes::Err(99)
}

fn eval_res(r: VmRes) -> i64 {
    match r {
        VmRes::Ok(v) => v,
        VmRes::Err(e) => -(e as i64),
    }
}

fn main() {
    // Bytecode program computing sum 5 + 4 + 3 + 2 + 1 = 15:
    // Stack holds [acc, n]
    // 0: PUSH 0      (acc = 0)
    // 2: PUSH 5      (n = 5)
    // loop at pc=4:
    // 4: DUP         ([acc, n, n])
    // 5: JZ 19       (if n == 0 jump to done -> [acc, n])
    // 7: SWAP        ([n, acc])
    // 8: OVER? Wait -> compute cleanly with SWAP/DUP:
    //    Better: sum = 0 + (5+4+3+2+1) with ADD/SUB/DUP/SWAP:
    //    Actually test PUSH 10, PUSH 20, ADD, PUSH 5, SUB, DUP, ADD -> ((10+20)-5)*2 = 50
    //    AND a real JZ countdown loop: PUSH 5; loop@2: DUP; JZ 10; PUSH 1; SUB; JMP 2; done@10: HALT -> 0
    let arith: [i64; 11] = [1, 10, 1, 20, 2, 1, 5, 3, 4, 2, 0];
    let loop_prog: [i64; 11] = [1, 5, 4, 7, 10, 1, 1, 3, 6, 2, 0];
    // Real accumulation with stack-only (1+2+3+4+5 = 15) unrolled? No, loop counter countdown!
    // Check: JMP 2 loops until 0 (tests DUP, JZ, PUSH, SUB, JMP, HALT)
    let underflow: [i64; 2] = [2, 0];
    let infinite: [i64; 2] = [6, 0];

    println(eval_res(run_vm(arith, 100)));
    println(eval_res(run_vm(loop_prog, 100)));
    println(eval_res(run_vm(underflow, 10)));
    println(eval_res(run_vm(infinite, 10)));
}
"#;
    let checked = check_source(src).unwrap_or_else(|e| panic!("typecheck failed: {:?}", e));
    let rep = verify_program(&checked, SolverMode::Builtin);
    assert!(
        rep.is_ok(),
        "VM verification failed: {:?}",
        rep.failures
            .iter()
            .map(|f| format!("{}: {} ({:?})", f.vc.kind, f.vc.description, f.outcome))
            .collect::<Vec<_>>()
    );
    let out = run_interpreted(src).unwrap();
    assert_eq!(out, vec!["50", "0", "-5", "-99"]);
}
