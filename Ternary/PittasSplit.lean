import Ternary.AntwrenLedger

/-! One assignment of every two-star interior zero, common to the three transverse letters. -/
namespace Ternary.Pittas
open Lower Chart
set_option maxHeartbeats 2970000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
open Koel
open Leafbird
open Stonechat
open Antwren
structure Split (q : Plate) (A B : Band) (x y : Mat) : Prop where
  assigned : ∀ i j, x i j+y i j+lit (interior q i j)=1
  left : ∀ k i j, x i j≤high (interior (A k) i j)
  right : ∀ k i j, y i j≤high (interior (B k) i j)

structure Side (q : Plate) (A : Band) : Prop where
  base : Rules q
  plates : ∀ i, Rules (A i)
  cap : sumRate A+rate q≤12

variable {q : Plate} {A B : Band} {x y : Mat}

theorem choose_split
    (h : ∀ i j, interior q i j=0 →
      (∀ k, 2≤interior (A k) i j) ∨ (∀ k, 2≤interior (B k) i j)) :
    ∃ x y, Split q A B x y := by
  let b (i j : Ltr) := line fun k => interior (A k) i j
  let l (i j : Ltr) := if interior q i j=0 then b i j else 0
  let r (i j : Ltr) := if interior q i j=0 then 1-b i j else 0
  refine ⟨l,r,?_,?_,?_⟩
  · intro i j
    have v : b i j≤1 := unit_line _
    unfold l r lit;split <;> omega
  · intro k i j
    have v : b i j≤high (interior (A k) i j) := under _ k
    unfold l;split <;> omega
  intro k i j
  unfold r
  split
  next e =>
    rcases h i j e with t|t
    · have v : b i j=1 := marked _ t
      omega
    simp only [high,ite_eq_left (t k)]
    omega
  exact Nat.zero_le _

theorem statement (u : Side q A) (v : Side q B) (t : Split q A B x y) :
    Account q A B (sq x) (sq y) := by
  refine ⟨u.base,u.cap,v.cap,?_⟩
  rw [←sq_add,←sq_add]
  change sq (fun i j => x i j+y i j+lit (interior q i j))=9
  simp only [t.assigned]
  rfl

theorem shared {k : Ltr} (t : Split q A B x y) :
    sq x≤hot (interior (A k)) := sq_le (t.left k)

theorem other_shared {k : Ltr} (t : Split q A B x y) :
    sq y≤hot (interior (B k)) := sq_le (t.right k)

theorem reversed (t : Split q A B x y) (i j : Ltr) :
    y i j+x i j+lit (interior q i j)=1 := by
  rw [Nat.add_comm (y i j)];exact t.assigned i j

end Ternary.Pittas
