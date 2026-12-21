import Ternary.RingCensus
import Ternary.RingCornersMass
import Ternary.RingBudgetBlocks

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d}

/-- The common carrier on a thin wing persists on the parallel starred cube. -/
def ThinWing (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) :=
  ∃ t i, (i=2 ∨ i=4) ∧ isPair (axis t (f i)) = 0 ∧
    Skip x t (f 0) (f 1) (f 3) ∧ Cube L x b c t (f 0) (f 1) (f 3) ∧
    ∀ y, Vertex x b c (f 0) (f 1) (f 3) y →
      t ∈ atPoint L (put y (f i) none) ∧ 2 ≤ count L (put y (f i) none)

def SplitWing (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) :=
  24 ≤ Rim.weight L x b c (f 0) (f 1) (f 3) ∧
    ∃ t s, t ≠ s ∧ Skip x t (f 0) (f 1) (f 3) ∧ Skip x s (f 0) (f 1) (f 3) ∧
      t ∈ atPoint L (flip b (flip b (flip b x (f 0)) (f 1)) (f 3)) ∧
      s ∈ atPoint L (flip c (flip c (flip c x (f 0)) (f 1)) (f 3))

theorem wing_cases (h : Peak L x b c) (w : Wheel L x b f)
    (n : ¬WideAt L x b c f) : ThinWing L x b c f ∨ SplitWing L x b c f := by
  have a := w.sep (by decide : (0:Fin 5) ≠ 1)
  have z := w.sep (by decide : (1:Fin 5) ≠ 3)
  have k := w.sep (by decide : (3:Fin 5) ≠ 0)
  obtain ⟨_,t,s,cut,cut',mt,ms,e⟩ := Rim.fork h.cov h.cap h.pair h.five h.rb h.rc h.qb h.qc
    (w.gold 0) (w.gold 1) (w.gold 3) a z k (w.arc 0).1 (w.arc 1).2 (w.arc 3).2
  rcases e with ⟨rfl,q⟩|⟨ne,weight,_⟩
  case inr => exact .inr ⟨weight,t,s,ne,cut,cut',mt,ms⟩
  have u := (together h.cov h.pair (w.gold 0) (w.gold 1) (w.gold 3) a z k mt ms).1
  obtain ⟨i,hi,sm⟩ : ∃ i : Fin 5, (i=2 ∨ i=4) ∧ isPair (axis t (f i)) ≠ 1 := by
    apply Classical.byContradiction;intro no
    apply n;refine ⟨t,(Carrier.marked.mp mt).1,cut,q,?_⟩
    intro i;apply Classical.byContradiction;intro bad
    by_cases v : i=2 ∨ i=4
    · exact no ⟨i,v,bad⟩
    apply bad;apply u
    rcases fiveCases i with rfl|rfl|rfl|rfl|rfl <;> grind
  have small : isPair (axis t (f i)) = 0 ∧ edge (axis t (f i)) none = 1 := by
    generalize axis t (f i) = side at *
    cases side <;> first | contradiction | exact ⟨rfl, by rename_i j; revert j; decide +kernel⟩
  refine .inl ⟨t,i,hi,small.1,cut,q,?_⟩
  rintro y ⟨r,s,l,hr,hs,hl,rfl⟩
  have yes := ringTurn (q r s l hr hs hl) none (f i) small.2
  refine ⟨yes,?_⟩
  generalize put _ (f i) none = y at *
  have nz : count L y ≠ 0 := by
    rw [←point_size];intro e;rw [List.length_eq_zero_iff.mp e] at yes;contradiction
  have par : count L y % 4 + 2*carry L y = 2 := carry_formula h.cov _
  omega

def Obstacle (L : List (Box d)) (x : Window d) :=
  ∃ b c, Centre L x b c ∧ 18 < Junction.bill L x ∧
    (¬Regular L x b ∨ ¬Regular L x c ∨ ¬Quiet L x b ∨ ¬Quiet L x c ∨
      ∃ f, Wheel L x b f ∧ ¬WideAt L x b c f ∧ (ThinWing L x b c f ∨ SplitWing L x b c f))

theorem obstruction (cov : Double L) (cap : Five L) (e : 18 < Junction.bill L x)
    (no : ¬(21 < Junction.bill L x ∧ Purse.PaidFar L x)) : Obstacle L x := by
  obtain ⟨b,c,p⟩ := centre cov (branches (by omega : Junction.bill L x ≠ 0)).1
  refine ⟨b,c,p,e,?_⟩
  by_cases rb : Regular L x b
  case neg => exact .inl rb
  right;by_cases rc : Regular L x c
  case neg => exact .inl rc
  right;by_cases qb : Quiet L x b
  case neg => exact .inl qb
  right;by_cases qc : Quiet L x c
  case neg => exact .inl qc
  right
  have h : Peak L x b c := ⟨cov,cap,p,e,rb,rc,qb,qc⟩
  obtain ⟨f,w⟩ := wheel h
  by_cases full : ∀ i, WideAt L x b c (rot f i)
  · have := (rebate22 h w full).1
    exact (no ⟨by omega,paid22 h w full⟩).elim
  obtain ⟨r,m⟩ := Classical.not_forall.mp full
  exact ⟨rot f r,w.spin r,m,wing_cases h (w.spin r) m⟩

open Purse
noncomputable def missed (L : List (Box d)) (x : Window d) := flag (Obstacle L x)

private theorem tally (cov : Double L) (w : Five L) :
    census 1 1 (Junction.large L) + census 1 1 (peak L) ≤
    2*census 1 1 (covered L) + 2*census 1 1 (missed L) := by
  rw [←census_add,←census_mul,←census_mul,←census_add]
  apply census_mono;intro x
  unfold Junction.large peak covered missed
  by_cases p : 18 < Junction.bill L x
  · by_cases n : 21 < Junction.bill L x ∧ PaidFar L x
    · rw [ite_eq_left n]; split <;> split <;> omega
    rw [flagged (obstruction cov w p n)]; (repeat' split) <;> omega
  rw [ite_eq_right p,ite_eq_right (by omega : ¬21 < Junction.bill L x)]
  omega

theorem ninth {R : List (Box 9)} (cov : Double R) (w : Five R) (m : R.length < 512) :
    6145 + 4*census 1 1 (Junction.high R) + census 1 1 (covered R) ≤
      6*census 1 1 (Junction.charged R) + 2*census 1 1 (missed R) := by
  have := far_nine cov w m
  have := tally cov w
  omega

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
