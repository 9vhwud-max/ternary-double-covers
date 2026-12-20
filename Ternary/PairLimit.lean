import Ternary.HardFaces

/-! In a mixed plane, at most two parallel rows can be entirely in Y.
An exterior bit witnessing activity has even support on every transverse
line, so it excludes at least two distinct rows. -/
namespace Ternary.Active.Refine.Cascade
open Chart Lower
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop}

theorem missing_two {i j : Fin d} {x : Window d} (ai : ¬ A i) (aj : ¬ A j) (ne : i ≠ j)
    (bad : ∃ u v, Y L A (put (put x i u) j v) = 0) :
    sum4 (fun u => if ∀ v, Y L A (put (put x i u) j v) = 1 then 1 else 0) ≤ 2 := by
  obtain ⟨u,v,z⟩ := bad
  obtain ⟨k,b,p⟩ : ∃ k, A k ∧ field L k (put (put x i u) j v) % 2 = 1 := by
    apply Classical.byContradiction
    intro h
    have := Y_eq.mpr h
    omega
  have outside : k ≠ i ∧ k ≠ j := ⟨fun e => ai (e ▸ b),fun e => aj (e ▸ b)⟩
  let f (t) := field L k (put (put x j v) i t) % 2
  have even : sum4 f % 2 = 0 := by
    have q := field_line L (put x j v) k i outside.1
    simp only [sum4,sum3,f] at *
    omega
  have pos : 0 < sum4 f := by
    have e : f u = 1 := by rw [put_comm _ _ _ _ _ ne] at p; exact p
    obtain ⟨a,b,c,_,_,h⟩ := arrange (fun _ => 0) u
    rw [←h,e]
    omega
  let r (t) := if ∀ s, Y L A (put (put x i t) j s) = 1 then 1 else 0
  have bound (t) : r t + f t ≤ 1 := by
    unfold r f
    split
    · rename_i h
      have off : field L k (put (put x i t) j v) % 2 ≠ 1 :=
        fun e => Y_eq.mp (h v) ⟨k,b,e⟩
      rw [put_comm _ _ _ _ _ ne] at off
      omega
    omega
  have q := bound none
  have s := bound (some 0)
  have t := bound (some 1)
  have w := bound (some 2)
  change sum4 r ≤ 2
  simp only [sum4,sum3] at pos even ⊢
  omega

end Ternary.Active.Refine.Cascade
