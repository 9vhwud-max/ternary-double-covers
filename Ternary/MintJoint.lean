import Ternary.MintJointBase

/-! Along a second all-pair axis of a fixed child, the free bits of the
parent and child cannot both spend the same two marked occurrences. -/
namespace Ternary.MintJoint
open Lower Chart DawnMix CometCore HaloAxis KiteFace Active SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2200000
variable {d : Nat}

private theorem fixedCount (B : List (Box (d+1))) (j : Fin (d+1)) (t : Fin 3) (x : Window d) :
    count B (extendAt x j (some t)) = count (restrictList B j t) x := by
  unfold count
  rw [restrict_total]
  apply congrArg (total B)
  funext b
  simp only [oddHit,LimeHue.fixedVol]
  have h : (axis b j).hit t = 0 ∨ (axis b j).hit t = 1 := by
    cases axis b j <;> simp only [Side.hit] <;> split <;> omega
  rcases h with e|e <;> simp [e]

private theorem three (f q : Cut → Nat) (w : Nat)
    (p : f none = 0) (u : f (some 0)+f (some 1)+f (some 2) ≤ 2)
    (a : ∀ v, 2*f v ≤ q v) (b : ∀ v, 2*w ≤ q (some v)) :
    2*(f none + (f (some 0)+f (some 1)+f (some 2))) + 2*w ≤
      q none + (q (some 0)+q (some 1)+q (some 2)) := by
  have := a (some 0);have := a (some 1);have := a (some 2)
  have := b 0;have := b 1;have := b 2
  by_cases w=0 <;> omega

variable {A : List (Box (d+2))}

theorem localTrade (h : ∀ t, tally A t % 2 = 0) (i : Fin (d+2)) (v : Fin 3) (j : Fin (d+1))
    (pi : ∀ b ∈ A, ∃ w, axis b i = .omitOne w)
    (pj : ∀ b ∈ restrictList A i v, ∃ w, axis b j = .omitOne w) (x : Window d) :
    let f := fun u => bit A (KiteFace.star i (extendAt x j u))
    let q := fun u => count (restrictList A i v) (extendAt x j u)
    2*(f none + (f (some 0)+f (some 1)+f (some 2))) +
        2*bit (restrictList A i v) (KiteFace.star j x) ≤
      q none + (q (some 0)+q (some 1)+q (some 2)) := by
  intro f q
  have a (u) : 2*f u ≤ q u := paid h i pi v (extendAt x j u)
  have b (u) : 2*bit (restrictList A i v) (KiteFace.star j x) ≤ q (some u) := by
    dsimp only [q]
    rw [fixedCount]
    exact paid (LimeProfile.fixed h i v) j pj u x
  have p : f none = 0 := by
    have w : q none = 0 := noStar j pj x
    have := a none;omega
  refine three f q _ p ?_ a b
  have t (u : Cut) := FlareCut.evenTotal h (KiteFace.star i (extendAt x j u))
  have := t (some 0);have := t (some 1);have := t (some 2)
  have z := across A i j x
  dsimp only [f,bit] at p z ⊢
  omega

theorem trade (h : ∀ t, tally A t % 2 = 0) (i : Fin (d+2)) (v : Fin 3) (j : Fin (d+1))
    (pi : ∀ b ∈ A, ∃ w, axis b i = .omitOne w)
    (pj : ∀ b ∈ restrictList A i v, ∃ w, axis b j = .omitOne w) :
    2*census 1 1 (fun x => bit A (KiteFace.star i x)) +
        2*census 1 1 (fun x => bit (restrictList A i v) (KiteFace.star j x)) ≤
      (restrictList A i v).length*2^(d+1) := by
  rw [Nat.mul_comm _ (2^(d+1)),←census_count,Iris.lineCensus j,
      Iris.lineCensus j (count (restrictList A i v)),←census_mul,←census_mul,←census_add]
  exact census_mono 1 1 (localTrade h i v j pi pj)

end Ternary.MintJoint
