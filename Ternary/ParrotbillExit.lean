import Ternary.ParrotbillShare

/-! A closed block of any standard size has a one-unit star allowance, even without the point tests. -/
namespace Ternary.Parrotbill
open Lower Chart
set_option maxHeartbeats 3010000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {n : Nat} {X Y : Path (Fin n)} {u : Cut} {i : Fin n} {f : Fin n → Fin d}
open Broadbill Fernbird Songlark
theorem strong_exit (q : Region f A M) (s : Valid X) (w : X.length=n)
    (r : Trogon.Starred X) (z : Songlark.toll f A M X=0) : ∃ i, (i,none)∈X ∧
      ∀ v, 2≤Songlark.toll f A M (Trogon.replaceStar X i v) := by
  have c := cushion q s
  unfold Songlark.weight at c
  rw [z,show n-X.length=0 by omega,Nat.pow_zero] at c
  have y : mass id A (relabel f X)+mass id M (relabel f X)<2^(d-(relabel f X).length) := by
    rw [mass_relabel,mass_relabel,relabel_len];omega
  obtain ⟨j,m,e⟩ := Weka.burst (valid_relabel q.block.inj s) (guarded q s w)
    (external q) (agrees q r) y
  obtain ⟨⟨i,u⟩,hi,a⟩ := relabel_mem.mp m
  simp at a
  obtain ⟨rfl,rfl⟩ := a
  refine ⟨i,hi,?_⟩
  intro v
  have t := e v
  rw [Goawaybird.rename f q.block.inj,mass_relabel,mass_relabel,relabel_len] at t
  unfold Songlark.toll Songlark.weight
  have l : (Trogon.replaceStar X i v).length=X.length := by simp [Trogon.replaceStar]
  rw [l,show n-X.length=0 by omega,Nat.pow_zero]
  omega

theorem rules (q : Region f A M) : Crane.Quote (Songlark.toll f A M) := by
  refine ⟨?_,fun s _ e => share q s e,fun s w => strong_exit q s w⟩
  intro X Y a
  unfold Songlark.toll Songlark.weight
  rw [a.length_eq,mass_perm f A a,mass_perm f M a]

theorem exit_price {g : Fin n → Fin (d+1)} (q : Region g L U) (w : Crane.Standard n) :
    ∃ i, 2^d≤(singles L (g i)).length+(singles U (g i)).length+1 := by
  obtain ⟨i,e⟩ := w _ (rules q)
  have t := cushion q (show Valid [(i,none)] by simp [Valid])
  have y (Z : List (Box (d+1))) : mass g Z [(i,none)]=(singles Z (g i)).length := by
    rw [←mass_relabel]
    change mass id Z ((g i,none)::relabel (old (g i)) [])=_
    rw [mass_cut,mass_empty];rfl
  unfold Songlark.weight at t
  rw [y,y] at t
  change 2^d+Songlark.toll g L U [(i,none)]=
    (singles L (g i)).length+(singles U (g i)).length+2^(n-1) at t
  exact ⟨i,by omega⟩

end Ternary.Parrotbill
