import Ternary.OpalPrice
import Ternary.OpalQuiet
import Ternary.OpalMerge
import Ternary.OpalSmall

/-! Only the balanced 4+4+4 pair classes can survive a singleton coordinate. -/
namespace Ternary.Opal
open Lower Chart DawnMix CometCore HaloAxis KiteFace KiteCore
set_option maxHeartbeats 3000000
variable {d : Nat} {A M : List (Box (d+1))}

private theorem absent {i : Fin (d+1)} {w : Fin 3}
    (e : (restrictList A i w).length = 0) (b : Box (d+1)) (m : b ∈ A) :
    (axis b i).hit w ≠ 1 := by
  intro t
  unfold restrictList at e
  rw [List.length_map] at e
  have n : b ∈ A.filter (fun c => decide ((axis c i).hit w=1)) :=
    List.mem_filter.mpr ⟨m,by simp [t]⟩
  have u := List.length_pos_of_mem n
  omega

private theorem failed (h : Mixed A M) (s : A.length=15)
    (bad : A.length+M.length < 2^(d+1)) (i : Fin (d+1)) (w v : Fin 3)
    (e : sparse (total A (flag i)) (restrictList A i w).length (restrictList A i v).length) :
    False := by
  obtain ⟨z,big,small⟩ := e
  have t := LimeProfile.balance A i v
  refine OpalSmall.exclude h s bad i v w ?_ (by omega) small
  intro b m
  have p := absent z b m
  cases r : axis b i with
  | one j =>
    by_cases u : v=j
    · simp [u]
    simp [Side.hit,u,Ne.symm u]
  | omitOne j =>
    have eq : w=j := by
      apply Classical.byContradiction;intro u
      simp [r,Side.hit,u] at p
    simp [eq]

theorem shape (h : Mixed A M) (s : A.length=15) (bad : A.length+M.length < 2^(d+1))
    (lo : KiteCore.Local A M) (i : Fin (d+1)) :
    total A (flag i)=0 ∨ (total A (flag i)=3 ∧ ∀ v, amount A i v=1 ∧
      (hue A i v).length=4 ∧ (restrictList A i v).length=9) := by
  by_cases u : total A (flag i)=0
  · exact Or.inl u
  have a := Mint.noUnit (LimeFree.evenSingles (A:=A) (fun t => by have := h t;omega) i)
  rw [LimeProfile.singles] at a
  have q := OpalMerge.notTwo h s bad i
  have z := OpalQuiet.changes (@weak) h s bad lo i
  have p := (price (EmberLift.twice h) s i z (by omega)).2
    (by omega) (OpalMerge.three h s bad i)
  have t := Lime.demand h (k:=1) (by omega)
  rw [s] at t
  rcases p t with ⟨f,x,y,r⟩|k|k|k|k|k|k
  · refine Or.inr ⟨f,fun v => ?_⟩
    have b := OpalMerge.three h s bad i f v
    have c := LimeProfile.balance A i v
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
  all_goals exact False.elim (failed h s bad i _ _ k)

end Ternary.Opal
