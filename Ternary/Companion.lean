import Ternary.ModelGap

/-! A forbidden triple of sections at just one ordinary axis. -/
namespace Ternary.Joint
open Lower Chart
variable {L : List (Box 9)} {s i j : Fin 9} {v p q : Fin 3}

theorem siblings (v : Fin 3) : ∃ p q, p ≠ v ∧ q ≠ v ∧
    ∀ r, (Side.omitOne r).hit v ≤ (Side.omitOne r).hit p + (Side.omitOne r).hit q := by
  revert v; decide +kernel

theorem companion_cap (hji : j ≠ i)
    {j' k : Fin 8} (hjk : j' ≠ k)
    (hj : ∀ x : Box 9, axis (shrink x i) j' = axis x j)
    (hfull : sumI (Xij L j) = Xij L j i)
    (hle : ∀ r, (Side.omitOne r).hit v ≤ (Side.omitOne r).hit p + (Side.omitOne r).hit q) :
    Xij (restrictList L i v) j' k ≤
      Xij (restrictList L i p) j' k + Xij (restrictList L i q) j' k := by
  suffices hu : Xij (restrictList L i v) j' k + Xij L j i ≤
      Xij (restrictList L i p) j' k + Xij (restrictList L i q) j' k + sumI (Xij L j) by omega
  rw [deg2]
  simp only [Xij,hji,hjk,ite_false,restrict_total, ← total_plus]
  apply total_le
  intro x _
  rw [hj,pairs_shrink x i]
  have hv : (axis x i).hit v ≤ 1 := by cases axis x i <;> simp [Side.hit] <;> split <;> omega
  cases he : axis x i with
  | one r =>
    cases axis x j <;> cases axis (shrink x i) k <;> simp [he,isPair] at hv ⊢ <;> grind
  | omitOne r =>
    have := hle r
    cases axis x j <;> cases axis (shrink x i) k <;> simp [isPair] <;> grind

end Ternary.Joint
