import Ternary.GaleOdd
import Ternary.GaleTieLocal
import Ternary.Marginal

/-! Paying for empty ordinary traces by transporting marked masks. -/
namespace Ternary.Gale
open Lower Chart DawnMix EmberPattern FlarePick GaleTie
set_option maxHeartbeats 2800000
variable {d : Nat} {A M : List (Box (d+3))}

def core (A M : List (Box (d+3))) (x : Window d) :=
  data x A + left M first second third (tailVol x)

def fee (M : List (Box (d+3))) (x : Window d) :=
  tax M first second third (tailVol x)

def heat (A M : List (Box (d+3))) (x : Window d) :=
  if 2 ≤ data x A then 2*two M x else 0

def influx (f : Window d → Nat) (x : Window d) :=
  sumI fun i : Fin d => if axis x i = none then sum3 (fun j => f (child x i j)) else 0

theorem localPrice (h : Mixed A M) (p : Pairs A) (x : Window d) :
    7 ≤ core A M x ∧ core A M x ≤ qty A M x ∧
    (8 ≤ qty A M x → 27 ≤ 3*qty A M x + GaleTie.gap A M x) ∧
    (qty A M x < 8 → data x A = 0) ∧
    45 + heat A M x ≤ 3*core A M x + 2*Gale.fee M x := by
  have a : wide A first := fun b n => (p b n).1
  have b : wide A second := fun b n => (p b n).2.1
  have c : wide A third := fun b n => (p b n).2.2
  have h0 := rows h x
  have t := toll M first second third (tailVol x)
  have u1 := (prices a b c h0).1
  have v1 := (prices b c a (turn h0)).1
  have w1 := (prices c a b (turn (turn h0))).1
  have q := bands a b c h0
  have s := splitCost M x
  have g := (GaleTie.band h p x).1
  have e := combined a b c h0
  have qa := cheapLayer a b c h0
  have qb := cheapLayer b c a (turn h0)
  have qc := cheapLayer c a b (turn (turn h0))
  have y := (budget M first second third (tailVol x)).1
  unfold planeSum lineSum at t
  unfold planeSum at s
  unfold heat core Gale.fee
  unfold qty data at g ⊢
  by_cases k : marked A (tailVol x) ≤ 3
  · have := opposite a b c h0 k
    have := opposite b c a (turn h0) k
    have := opposite c a b (turn (turn h0)) k
    split <;> omega
  split <;> omega

theorem rescue (h : Mixed A M) (p : Pairs A) (x : Window d) (u : qty A M x < 8) :
    ∃ i : Fin d, axis x i = none ∧ (∀ j, 2 ≤ data (child x i j) A) ∧
      2 * two M x ≤ sum3 (fun j => heat A M (child x i j)) := by
  have z := (localPrice h p x).2.2.2.1 u
  have l : data x M < 8 := by unfold qty at u;unfold data;omega
  obtain ⟨i,c,v⟩ := GaleSib.siblings h z (signal h x l)
  refine ⟨i,c,v,?_⟩
  have e : two M x ≤ tri (fun j => two M (child x i j)) :=
    GaleSib.transfer M only c
  simp only [sum3,heat,v,ite_true]
  simp only [tri] at e
  omega

theorem settlement (h : Mixed A M) (p : Pairs A) (x : Window d) :
    27 ≤ 3*qty A M x + GaleTie.gap A M x + influx (heat A M) x := by
  by_cases a : 8 ≤ qty A M x
  · have := (localPrice h p x).2.2.1 a;omega
  obtain ⟨i,c,_,t⟩ := rescue h p x (by omega)
  have r := sumI_ge (fun i : Fin d => if axis x i = none then
    sum3 (fun j => heat A M (child x i j)) else 0) i
  rw [ite_eq_left c] at r
  have := (GaleTie.band h p x).2.1
  unfold influx
  omega

/-- Even if three-pair masks were ignored by the old price, a globally
tight price forces at least eight marks counting those masks. -/
theorem noMixture (h : Mixed A M) (p : Pairs A)
    (tight : ∀ y, 3*core A M y + 2*Gale.fee M y = 45) (x : Window d) :
    8 ≤ qty A M x := by
  apply Classical.byContradiction;intro n
  obtain ⟨i,_,_,e⟩ := rescue h p x (by omega)
  have z (y) : heat A M y = 0 := by
    have := localPrice h p y;have := tight y;omega
  simp only [sum3,z] at e
  have g := GaleTie.band h p x
  have l := localPrice h p x
  have t := tight x
  unfold Gale.fee at t
  omega

end Ternary.Gale
