/- Author: Sonny. The source constraints coincide with ordinary acyclic circuit evaluation.
   Author: Sonny. -/
import SourceCodec
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace GCY.ShaHardness
open GCY.ShaReference

def evalWire (C : Circuit) (v : Fin C.inputs → Bool) (i : Fin (C.inputs+C.gates)) : Bool :=
  if h : i.val < C.inputs then v ⟨i.val,h⟩
  else
    let j : Fin C.gates := ⟨i.val-C.inputs,by omega⟩
    nand (evalWire C v (C.left j)) (evalWire C v (C.right j))
termination_by i.val
decreasing_by
  all_goals
    have hl := C.earlierLeft j
    have hr := C.earlierRight j
    dsimp [j] at *
    omega

@[simp] theorem eval_input (C : Circuit) (v : Fin C.inputs → Bool) (i : Fin C.inputs) :
    evalWire C v (inputWire C i) = v i := by
  rw [evalWire]
  simp [inputWire,i.isLt]

@[simp] theorem eval_gate (C : Circuit) (v : Fin C.inputs → Bool) (j : Fin C.gates) :
    evalWire C v (gateWire C j) = nand (evalWire C v (C.left j)) (evalWire C v (C.right j)) := by
  have hn : ¬(gateWire C j).val<C.inputs := by simp only [gateWire]; omega
  rw [evalWire,dite_eq_right hn]
  simp [gateWire]

theorem assignment_eval_unique (C : Circuit) (w : Fin (C.inputs+C.gates) → Bool)
    (hw : ∀ j, w (gateWire C j) = nand (w (C.left j)) (w (C.right j))) :
    ∀ i, w i = evalWire C (fun k => w (inputWire C k)) i := by
  have main : ∀ k, ∀ i : Fin (C.inputs+C.gates), i.val=k →
      w i = evalWire C (fun x => w (inputWire C x)) i := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro i hi
        rw [evalWire]
        split
        · rename_i h
          rfl
        · rename_i h
          let j : Fin C.gates := ⟨i.val-C.inputs,by omega⟩
          have hj : C.inputs+j.val=i.val := by dsimp [j]; omega
          have hg : gateWire C j=i := by apply Fin.ext; simp [gateWire,j]; omega
          have hl : (C.left j).val<k := by have hh:=C.earlierLeft j; omega
          have hr : (C.right j).val<k := by have hh:=C.earlierRight j; omega
          change w i = nand (evalWire C (fun x => w (inputWire C x)) (C.left j))
            (evalWire C (fun x => w (inputWire C x)) (C.right j))
          calc
            w i = w (gateWire C j) := congrArg w hg.symm
            _ = nand (w (C.left j)) (w (C.right j)) := hw j
            _ = _ := by rw [ih _ hl _ rfl,ih _ hr _ rfl]
  intro i
  exact main i.val i rfl

theorem circuitSAT_eval_iff (C : Circuit) :
    CircuitSAT C ↔ ∃ v : Fin C.inputs → Bool, evalWire C v C.output = true := by
  constructor
  · rintro ⟨w,hw,hout⟩
    refine ⟨fun i => w (inputWire C i),?_⟩
    rw [←assignment_eval_unique C w hw C.output]
    exact hout
  · rintro ⟨v,hv⟩
    refine ⟨evalWire C v,?_,hv⟩
    intro j
    exact eval_gate C v j

#print axioms assignment_eval_unique
#print axioms circuitSAT_eval_iff
end GCY.ShaHardness
