import Ternary.PrismJoint

namespace Ternary.Surge
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot
open scoped Classical
set_option maxHeartbeats 4000000

variable {d : Nat} {L : List (Box d)}

/-- Unused revenue of a whole serving line after paying its demand,
including the high-tariff supplement.  The four copies are retained. -/
noncomputable def extra (A : List (Box d)) (i : Fin d) (x : Window d) :=
  allAt i (give A (Junction.net A) 3 (backing A) i) x - allAt i (Junction.demand A i) x

noncomputable def profit (A : List (Box d)) :=
  sumI fun i => census 1 1 (extra A i)

theorem exactFund (h : Double L) (w : Five L) :
    profit L + 4*census 1 1 (fun x => sumI fun i => Junction.demand L i x) =
      4*census 1 1 (fun x => sumI fun i => give L (Junction.net L) 3 (backing L) i x) := by
  let F := give L (Junction.net L) 3 (backing L)
  have each (i : Fin d) (x : Window d) :
      allAt i (Junction.demand L i) x ≤ allAt i (F i) x := by
    by_cases s : serves L i x
    · obtain ⟨u,r⟩ := s.2
      simpa only [allAt,put_twice] using Junction.onLine h w (keep s u) r
    have n (u) : ¬serves L i (put x i u) := fun t =>
      s (by simpa only [put_twice,put_back] using keep t (axis x i))
    have zero (u) : Junction.demand L i (put x i u) = 0 := by
      simp [Junction.demand,Front.draw,vote,n]
    simp [allAt,sum4,sum3,zero]
  have eq (i) : census 1 1 (extra L i) + 4*census 1 1 (Junction.demand L i) =
      4*census 1 1 (F i) := by
    rw [←average i,←average i,←census_add]
    apply congrArg (census 1 1)
    funext x
    exact Nat.sub_add_cancel (each i x)
  rw [profit,census_sumI,census_sumI,←sumI_mul,←sumI_mul,←sumI_add]
  exact congrArg sumI (funext eq)

theorem surplus (h : Double L) (w : Five L) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 1080*census 1 1 (dark L) +
      240*census 1 1 (Junction.high L) + 20*census 1 1 (Junction.spare L) +
      20*census 1 1 (PrismLow.slack L) + 5*profit L ≤ 720*(2^d*L.length) + 20*census 1 1 (Junction.bill L) := by
  have := exactFund h w
  have e (x) : PrismLow.left L x + PrismLow.slack L x = PrismLow.right L x :=
    Nat.add_sub_of_le (Purse.point h w x)
  have a := congrArg (census 1 1) (funext e)
  change census 1 1 (fun x => PrismLow.left L x + PrismLow.slack L x) =
    census 1 1 (fun x => PrismLow.right L x) at a
  simp only [PrismLow.left,PrismLow.right,census_add,census_mul,census_const,census_count,
    show 1+3*1=4 by rfl] at a
  have := second h w
  omega

theorem pay (h : Double L) (w : Five L) (paid :
    4*census 1 1 (Junction.bill L) ≤ profit L + 112*census 1 1 (free L) +
      84*census 1 1 (residue L) + 216*census 1 1 (dark L) +
      48*census 1 1 (Junction.high L) + 4*census 1 1 (Junction.spare L)) :
    2^d < L.length := by
  have := surplus h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

/-- Can also be applied with the empty selection. -/
theorem joint (h : Double L) (w : Five L) {g : Fin d → Window d → Nat}
    (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (u : 144*4^d + 2520*Prism.chosen g ≤ 2520*census 1 1 (Prism.seen g) +
      11*profit L + 1232*census 1 1 (free L) + 924*census 1 1 (residue L) +
      528*census 1 1 (Junction.high L) + 44*census 1 1 (Junction.spare L) +
      144*census 1 1 (Junction.large L)) :
    2^d < L.length := by
  have := Prism.union h ok
  have := Vault.prism_dark h w
  apply pay h w;omega

end Ternary.Surge
