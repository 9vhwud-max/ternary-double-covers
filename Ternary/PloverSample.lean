import Ternary.PloverDraw

/-! The sampling inequality with one distinguished coordinate removed. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

def fee (x : Fin d → Nat) (f : List (Fin d) → Nat) (I : List (Fin d)) :=
  total I (fun i => x i*f (I.erase i))

private theorem fee_cons {i : Fin d} (hi : i∉I) (x : Fin d → Nat) (f : List (Fin d) → Nat) :
    fee x f (i::I) = x i*f I + fee x (fun l => f (i::l)) I := by
  unfold fee
  rw [total_cons,List.erase_cons_head]
  apply congrArg
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have he : i≠j := by intro h; exact hi (h.symm ▸ hj)
  rw [List.erase_cons_tail (by simpa using he)]

/-- Suppressing one coordinate in the test prevents that coordinate from
being paid for a second time at a nearby window. -/
theorem suppress (r t : Nat) (hd : J.Nodup) (x : Fin d → Nat)
    (f : List (Fin d) → Nat) (hf : ∀ I K, I ⊆ K → f I ≤ f K) :
    (r+t)*draw r t J (fee x f) ≤ r*total J x*draw r t J f := by
  induction J generalizing f with
  | nil => simp [draw,fee]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hd
    let g := fun I => f (i::I)
    have hg (I K : List (Fin d)) (hik : I ⊆ K) : g I≤g K := by
      apply hf
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hik h)
    have h0 : draw r t l f ≤ draw r t l g :=
      draw_le r t hl (fun I _ _ => hf I (i::I) (fun _ h => List.mem_cons_of_mem _ h))
    have h1 := Nat.mul_le_mul_left t (ih hl f hf)
    have h2 := Nat.mul_le_mul_left r (ih hl g hg)
    have h3 := Nat.mul_le_mul_left (r*r*x i) h0
    have e : draw r t l (fun I => fee x f (i::I)) =
        draw r t l (fun I => x i*f I + fee x g I) := by
      apply draw_eq r t hl
      exact fun I hs _ => fee_cons (fun h => hi (hs h)) x f
    rw [draw,e,draw_plus,draw_mul,draw,total_cons]
    unfold g at *
    grind

def axes : (d : Nat) → List (Fin d)
  | 0 => []
  | n+1 => 0 :: (axes n).map Fin.succ

theorem no_repeat (d : Nat) : (axes d).Nodup := by
  induction d with
  | zero => simp [axes]
  | succ n ih =>
    rw [axes,List.nodup_cons]
    exact ⟨by simp [Fin.succ_ne_zero], by
      have hh (l : List (Fin n)) (hn : l.Nodup) : (l.map Fin.succ).Nodup := by
        induction l with
        | nil => simp
        | cons i l hl =>
          obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
          rw [List.map_cons,List.nodup_cons]
          exact ⟨by simpa using hi,hl ht⟩
      exact hh _ ih⟩

theorem sums (f : Fin d → Nat) : total (axes d) f = sumI f := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [axes,total_cons,sumI,←ih]
    unfold total
    rw [List.map_map]; rfl

theorem axes_size (d : Nat) : (axes d).length = d := by
  induction d with
  | zero => rfl
  | succ n ih => simp [axes,ih]

end Ternary.Plover
