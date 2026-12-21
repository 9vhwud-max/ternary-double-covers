import Ternary.FoldEnd

/-! Echoes on the letter adjacent to a monochromatic star fibre. -/
namespace Ternary.Vault
open Active Chart Lower SupportCode
variable {n : Nat} {A : List (Box (n+1))}

private theorem starVolume (A : List (Box (n+1))) (w : Window n) :
    total (oddSlice A 0 none) (vol w) + 2*field A 0 (none,w) =
      total A (vol (none,w)) := by
  have shrink0 (b : Box (n+1)) : shrink b 0 = b.2 := by cases n <;> rfl
  induction A with
  | nil => rfl
  | cons b A ih =>
    unfold oddSlice field at ih ⊢
    have s : ∀ v, overlap none (.one v) = 1 := by decide
    have p : ∀ v, overlap none (.omitOne v) = 2 := by decide
    cases e : b.1 <;>
      simp [axis, total_cons, vol, markAt, shrink0, s,p,e,isPair] at ih ⊢ <;> omega

theorem echoParity (h : Double A) (w : Window n)
    (z : total (oddSlice A 0 none) (vol w) % 4 = 0) :
    field A 0 (none,w) % 2 = 1 := by
  have t := double_mod h (none,w)
  rw [←starVolume] at t
  omega

/-- The two natural numbers count odd tail hits by pairs omitting 1 and 2.
Only their parities are needed for the two other letters. -/
private theorem splitHits (mono : ∀ b ∈ A, isPair b.1 = 0 → b.1 = .one 0)
    (w : Window n) :
    ∃ u v : Nat,
      count A (some 0,w) = count A (none,w) + u + v ∧
      (count A (some 1,w) + u) % 2 = field A 0 (none,w) % 2 ∧
      (count A (some 2,w) + v) % 2 = field A 0 (none,w) % 2 := by
  induction A with
  | nil => exact ⟨0,0,rfl,rfl,rfl⟩
  | cons b A ih =>
    obtain ⟨u,v,x,y,z⟩ := ih (fun a m => mono a (List.mem_cons_of_mem b m))
    have t := mono b (by simp)
    have choices : b.1 = .one 0 ∨ b.1 = .omitOne 0 ∨ b.1 = .omitOne 1 ∨ b.1 = .omitOne 2 := by
      cases e : b.1 with
      | one a => exact Or.inl (e.symm.trans (t (by rw [e];rfl)))
      | omitOne a => rcases (by omega : a=0 ∨ a=1 ∨ a=2) with rfl|rfl|rfl <;> simp
    simp only [count,field] at x y z ⊢
    rcases choices with e|e|e|e
    case' inl => refine ⟨u,v,?_⟩
    case' inr.inl => refine ⟨u,v,?_⟩
    case' inr.inr.inl => refine ⟨u + vol w b.2 % 2,v,?_⟩
    case' inr.inr.inr => refine ⟨u,v + vol w b.2 % 2,?_⟩
    all_goals
      simp [total_cons,oddHit,vol,e,markAt,isPair,overlap,Side.hit] at x y z ⊢
      omega

theorem echo (h : Double A) (mono : ∀ b ∈ A, isPair b.1 = 0 → b.1 = .one 0)
    (w : Window n) (two : count A (none,w) = 2) (odd : field A 0 (none,w) % 2 = 1) :
    4 ≤ count A (some 0,w) := by
  obtain ⟨u,v,x,y,z⟩ := splitHits mono w
  have a : count A (some 1,w) % 2 = 0 := (on_line h 0 (none,w) (some 1)).2
  have b : count A (some 2,w) % 2 = 0 := (on_line h 0 (none,w) (some 2)).2
  omega

end Ternary.Vault
