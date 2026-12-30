import Ternary.MaskedowlSeparate

/-! All reserves for one growth are distinct and available. -/
namespace Ternary.Maskedowl
open Cycle Lift
set_option maxHeartbeats 6390000
set_option maxRecDepth 6396

open Palehead Greyshrike Helmetbird
variable {d t : Nat}

theorem advanced {z : Site t} : z ≠ nextSite z := by
  intro e
  have w := congrArg Prod.snd e
  exact Nat.ne_of_lt (Nat.lt_succ_self _) w

theorem belt (h : Nat) (P : Pack d) (z : Site t) (l r : P.Key)
    (a : gate z = true) :
    full (node h t P) (z,l,r) =
    grid [z,nextSite z] [l] [r] ++
    (grid [z,nextSite z] (P.extras l) [r] ++ grid [z,nextSite z] [l] (P.extras r)) := by
  change (z,l,r)::used P z l r = _
  simp only [used,a,↓reduceIte]
  rfl

theorem fit_step (h : Nat) (P : Pack d) (v : Valid P) {z : Site t} {l r : P.Key}
    (u : z∈sites t) (a : l∈P.keys) (b : r∈P.keys) :
    seated (node h t P) (z,l,r) := by
  unfold seated
  cases e : gate z with
  | false =>
    have s : full (node h t P) (z,l,r) = [(z,l,r)] := by
      change (z,l,r)::used P z l r = _
      simp [used,e]
    rw [s]
    change [(z,l,r)].Nodup ∧ ∀ y ∈ [(z,l,r)], y ∈ grid (sites t) P.keys P.keys
    refine ⟨by simp, ?_⟩
    intro y w
    rw [List.mem_singleton.mp w]
    exact grid_mem.mpr ⟨u,a,b⟩
  | true =>
    rw [belt h P z l r e]
    obtain ⟨sl,vl⟩ := v.fit l a
    obtain ⟨sr,vr⟩ := v.fit r b
    obtain ⟨nl,dl⟩ := List.nodup_cons.mp sl
    obtain ⟨nr,dr⟩ := List.nodup_cons.mp sr
    have base : [z,nextSite z].Nodup := by simp [advanced]
    constructor
    · apply seam (different base (by simp) (by simp))
      · apply seam (different base dl (by simp)) (different base (by simp) dr)
        rintro ⟨z',l',r'⟩ w y
        have c := List.mem_singleton.mp (grid_mem.mp y).2.1
        subst l'
        exact nl (grid_mem.mp w).2.1
      · rintro ⟨z',l',r'⟩ w y
        have c := List.mem_singleton.mp (grid_mem.mp w).2.1
        have f := List.mem_singleton.mp (grid_mem.mp w).2.2
        subst l'; subst r'
        rcases List.mem_append.mp y with y|y
        · exact nl (grid_mem.mp y).2.1
        · exact nr (grid_mem.mp y).2.2
    · have root {w} (p : w ∈ [z,nextSite z]) : w ∈ sites t := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at p
        rcases p with rfl | rfl
        · exact u
        · exact (valid_move u e).1
      rintro ⟨z',l',r'⟩ w
      change (z',l',r') ∈ grid (sites t) P.keys P.keys
      rw [grid_mem]
      change (z',l',r') ∈ grid [z,nextSite z] [l] [r] ++
        (grid [z,nextSite z] (P.extras l) [r] ++ grid [z,nextSite z] [l] (P.extras r)) at w
      simp only [List.mem_append,grid_mem,List.mem_singleton] at w
      rcases w with ⟨k,rfl,rfl⟩|⟨k,g,rfl⟩|⟨k,rfl,g⟩
      · exact ⟨root k,a,b⟩
      · exact ⟨root k,vl _ (List.mem_cons_of_mem _ g),b⟩
      · exact ⟨root k,a,vr _ (List.mem_cons_of_mem _ g)⟩

theorem valid_node (h t : Nat) (P : Pack d) (v : Valid P) :
    Valid (node h t P) := by
  refine ⟨amount h t P v,tiled h t P v,?_,continuations h t P v⟩
  change ∀ x ∈ grid (sites t) P.keys P.keys, _
  rintro ⟨z,l,r⟩ e
  have ⟨u,a,b⟩ := grid_mem.mp e
  exact fit_step h P v u a b

end Ternary.Maskedowl
