import Ternary.CormorantForce

namespace Ternary.Cormorant
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {α β γ : Type} {n b r q : Nat} {G H : List (List α)} {x y : List α} {s : α}

/-! A total order bounds simultaneous avoidance in the abstract model. -/

section
variable {d : Nat} {A : List (List (Fin d))} {l : List (Fin d)} {a i : Fin d}

/-- A total order gives a sharp example for the abstract forcing lemma. -/
def pivot (a i : Fin d) : Fin 3 :=
  if a=i then 0 else if a.val<i.val then 1 else 2

theorem pivot_eq (a i : Fin d) : pivot a i=0 ↔ i=a := by
  by_cases h : a=i
  · simp [h,pivot]
  · simp [pivot,h,Ne.symm h]; split <;> decide

def Eligible (l : List (Fin d)) (z : Fin d → Fin 3) (a : Fin d) :=
  ∀ i ∈ l, pivot a i≠z i

theorem three_pivots (z : Fin d → Fin 3) (a b c : Fin d)
    (ha : Eligible l z a) (hb : Eligible l z b) (hc : Eligible l z c)
    (ma : a ∈ l) (mb : b ∈ l) (mc : c ∈ l)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : False := by
  have mid (i j k : Fin d) (hi : Eligible l z i) (hj : Eligible l z j)
      (hk : Eligible l z k) (mj : j ∈ l) (ij : i.val<j.val) (jk : j.val<k.val) : False := by
    have x := hi _ mj
    have y := hj _ mj
    have w := hk _ mj
    simp [pivot,show i≠j by omega,ij] at x
    simp [pivot] at y
    simp [pivot,show k≠j by omega,show ¬ k.val<j.val by omega] at w
    omega
  by_cases habc : a.val<b.val ∧ b.val<c.val
  · exact mid _ _ _ ha hb hc mb habc.1 habc.2
  by_cases hacb : a.val<c.val ∧ c.val<b.val
  · exact mid _ _ _ ha hc hb mc hacb.1 hacb.2
  by_cases hbac : b.val<a.val ∧ a.val<c.val
  · exact mid _ _ _ hb ha hc ma hbac.1 hbac.2
  by_cases hbca : b.val<c.val ∧ c.val<a.val
  · exact mid _ _ _ hb hc ha mc hbca.1 hbca.2
  by_cases hcab : c.val<a.val ∧ a.val<b.val
  · exact mid _ _ _ hc ha hb ma hcab.1 hcab.2
  by_cases hcba : c.val<b.val ∧ b.val<a.val
  · exact mid _ _ _ hc hb ha mb hcba.1 hcba.2
  omega

open scoped Classical

noncomputable def options (z : Fin d → Fin 3) (l : List (Fin d)) :=
  l.filter fun a => decide (Eligible l z a)

theorem options_cap (z : Fin d → Fin 3) (nd : l.Nodup) : (options z l).length≤2 := by
  have nz : (options z l).Nodup := nd.sublist List.filter_sublist
  have ok (a : Fin d) (m : a ∈ options z l) : a ∈ l ∧ Eligible l z a :=
    ⟨(List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩
  generalize options z l = t at nz ok ⊢
  match t with
  | [] | [_] | [_,_] => simp
  | a::b::c::xs =>
    have f := ok a (by simp)
    have g := ok b (by simp)
    have h := ok c (by simp)
    simp only [List.nodup_cons,List.mem_cons,not_or] at nz
    exact False.elim (three_pivots z a b c f.2 g.2 h.2 f.1 g.1 h.1
      nz.1.1 nz.1.2.1 nz.2.1.1)

def ordered : List (List (Fin d)) → Ink (Fin d)
  | [], _, _ => 0
  | _::_, [], _ => 0
  | x::G, a::t, l => if l ∈ x then pivot a l else ordered G t l

theorem ordered_valid (nd : A.flatten.Nodup) :
    Valid A (fun _ => 0) (ordered A) := by
  induction A with
  | nil => simp [Valid]
  | cons l G ih =>
    intro t ht i hi
    obtain ⟨a,ha,u,hu,rfl⟩ := paths_cons.mp ht
    rw [ordered,List.mem_cons]
    by_cases h : i ∈ l
    · have no : i ∉ u := fun he => head_sep nd h (paths_axes hu he) rfl
      simp [h,no,pivot_eq]
    · have ne : i≠a := fun e => h (e.symm ▸ ha)
      rw [List.flatten_cons,List.mem_append] at hi
      rw [List.flatten_cons,List.nodup_append] at nd
      simp [h,ne,ih nd.2.1 _ hu i (hi.resolve_left h)]

theorem ordered_options (nd : A.flatten.Nodup) (z : Fin d → Fin 3)
    (hl : l ∈ paths A) (hz : ∀ i ∈ A.flatten, ordered A l i≠z i) :
    l ∈ paths (A.map (options z)) := by
  induction A generalizing l with
  | nil => exact hl
  | cons x G ih =>
    obtain ⟨a,ha,u,hu,rfl⟩ := paths_cons.mp hl
    rw [List.map_cons]
    apply prepend
    · apply List.mem_filter.mpr
      refine ⟨ha,decide_eq_true ?_⟩
      intro i hi
      have h := hz i (by simp [hi])
      simpa [ordered,hi] using h
    · have n := nd
      rw [List.flatten_cons,List.nodup_append] at n
      apply ih n.2.1 hu
      intro i hi
      have out : i∉x := fun m => head_sep nd m hi rfl
      simpa [ordered,out] using hz i (by simp [hi])

theorem option_count (nd : A.flatten.Nodup) (z : Fin d → Fin 3) :
    (paths (A.map (options z))).length ≤ 2^A.length := by
  induction A with
  | nil => simp [paths]
  | cons x G ih =>
    rw [List.flatten_cons,List.nodup_append] at nd
    rw [List.map_cons,paths,List.length_map,product_size,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul (options_cap z nd.1) (ih nd.2.1)

theorem sharp (nd : A.flatten.Nodup) (z : Fin d → Fin 3)
    (S : List (List (Fin d))) (sub : S ⊆ paths A) (un : S.Nodup)
    (hz : ∀ t ∈ S, ∀ i ∈ A.flatten, ordered A t i≠z i) :
    S.length≤2^A.length :=
  Nat.le_trans (un.length_le_of_subset
    (fun t ht => ordered_options nd z (sub ht) (hz t ht))) (option_count nd z)
end

end Ternary.Cormorant
