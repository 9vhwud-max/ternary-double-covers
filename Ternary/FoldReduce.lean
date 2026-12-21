import Ternary.FoldCode

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}
variable {v : Fin 5 → Fin 3} {e : Box d}

section
variable {α β : Type}

private theorem cancelList (p : α → β) (D : List α) :
    ∃ S : List α, (∀ t ∈ S, t ∈ D) ∧ (S.map p).Nodup ∧
      ∀ g : β → Nat, total S (fun t => g (p t)) % 2 =
        total D (fun t => g (p t)) % 2 := by
  induction D with
  | nil => exact ⟨[],by simp⟩
  | cons t l ih =>
    obtain ⟨S,sub,nd,odd⟩ := ih
    by_cases e : p t ∈ S.map p
    · obtain ⟨u,mu,eq⟩ := List.mem_map.mp e
      obtain ⟨A,B,rfl⟩ := List.append_of_mem mu
      refine ⟨A++B,?_,?_,?_⟩
      · intro y m;apply List.mem_cons_of_mem;apply sub
        simp only [List.mem_append,List.mem_cons] at *;grind
      · simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at nd ⊢
        exact ⟨nd.1,nd.2.1.2,fun a h b k => nd.2.2 a h b (List.mem_cons_of_mem _ k)⟩
      intro g
      have := odd g
      simp only [total,List.map_append,List.map_cons,List.sum_cons,List.sum_append,eq] at this ⊢
      omega
    refine ⟨t::S,?_,by simp [nd,e],?_⟩
    · intro y m
      rcases List.mem_cons.mp m with rfl|m
      · simp
      exact List.mem_cons_of_mem _ (sub _ m)
    intro g; have := odd g
    simp only [total_cons];omega

end

theorem sixCodes (h : Peak L x b c) (w : Wheel L x b f)
    (no : ∀ r, ¬Spans L x b c (rot f r)) :
    ∃ D : List (Box d), (∀ t ∈ D, t ∈ L ∧ NewBox x b c t f) ∧
      (D.map (colour5 x b c f)).Nodup ∧ Span.Odd D (colour5 x b c f) ∧
      6 ≤ D.length ∧
      ∀ v ∈ D.map (colour5 x b c f),
        total (secondaries L x b c f) (fun t => flag (colour5 x b c f t = v)) % 2 = 1 := by
  let p := colour5 x b c f
  obtain ⟨D,sub,nd,par⟩ := cancelList p (secondaries L x b c f)
  have odd : Span.Odd D p := by
    intro r i j k hi hj hk
    exact (par (Span.hit (fun a => a) r i j k)).trans (jointOdd h w no r i j k hi hj hk)
  refine ⟨D,fun t m => inSecond.mp (sub t m),nd,odd,Span.six odd.complete,?_⟩
  intro v m
  have eq (s : List (Fin 5 → Fin 3)) (n : s.Nodup) :
      total s (fun y => flag (y=v)) = flag (v ∈ s) := by
    induction s with
    | nil => simp [flag]
    | cons x l ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp n
      rw [total_cons,ih b]
      by_cases q : x=v
      · subst x;simp [flag,a]
      simp [flag,q,Ne.symm q]
  have z := eq _ nd
  rw [flagged m] at z
  have j := par (fun u => flag (u=v))
  simp only [total,List.map_map,Function.comp_def] at z j
  exact j.symm.trans (by rw [z])

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
