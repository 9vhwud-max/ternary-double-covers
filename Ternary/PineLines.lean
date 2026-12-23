import Ternary.PineRoute

/-! Odd empty parents. The transverse test counts one omitted colour on every child. -/
namespace Ternary.Chart.Pine
open Lower Cube
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)}

def live (L : List (Box d)) (c : Window d) (i : Fin d) : Nat :=
  if axis c i = none then 0 else if (units L (put c i none)).length = 0 then
    (edges L (put c i none) i).length % 2 else 0

def wider (L : List (Box d)) (c : Window d) (i : Fin d) :=
  live L c i - good L c i
def count (L : List (Box d)) (c : Window d) := sumI (live L c)
def wide (L : List (Box d)) (c : Window d) := sumI (wider L c)

theorem live_bit (L : List (Box d)) (c : Window d) (i : Fin d) :
    live L c i ≤ 1 := by unfold live; split <;> (try split) <;> omega

theorem live_sum (L : List (Box d)) (c : Window d) (i : Fin d) :
    live L c i = good L c i + wider L c i := by
  have hg : good L c i ≤ live L c i := by
    unfold live good
    split
    · omega
    split
    · split <;> omega
    · omega
  unfold wider; omega

theorem count_sum (L : List (Box d)) (c : Window d) :
    count L c = goodN L c + wide L c := by
  rw [count,goodN,wide,←sumI_add]
  exact congrArg sumI (funext (live_sum L c))

theorem live_child (L : List (Box d)) (c : Window d) (i : Fin d)
    (hi : axis c i = none) (v : Fin 3) :
    live L (child c i v) i =
      if (units L c).length = 0 then (edges L c i).length % 2 else 0 := by
  simp only [live, child_axis, undo_child c i v hi, Option.some_ne_none, ite_false]

theorem parent {c : Window d} {i : Fin d} (e : live L c i = 1) :
    ∃ (p : Window d) (v : Fin 3), axis p i = none ∧ units L p = [] ∧
      (edges L p i).length % 2 = 1 ∧ child p i v = c := by
  have hn : axis c i ≠ none := by intro he; simp [live,he] at e
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨ht,hs⟩ := restored c i v hv
  let p := put c i none
  change child p i v = c at hs
  refine ⟨p,v,ht,?_,?_,hs⟩
  · rw [← hs, live_child L p i ht v] at e
    split at e
    · exact List.length_eq_zero_iff.mp (by assumption)
    · contradiction
  · rw [← hs, live_child L p i ht v] at e
    split at e <;> omega

theorem live_pair {c : Window d} {i : Fin d} (e : live L c i = 1)
    (b : Box d) (hb : b ∈ units L c) : isPair (axis b i) = 1 := by
  obtain ⟨p,v,hp,hz,-,rfl⟩ := parent e
  rw [child_edges L p hz i hp] at hb
  exact edge_pair L p i b (List.mem_filter.mp hb).1

theorem pair_allowance (L : List (Box d)) (c : Window d) (b : Box d) (hb : b ∈ units L c) :
    count L c + excluded L c b ≤ pairs b := by
  rw [count, excluded, ←sumI_add, ←sumI_pairs]
  apply sumI_mono; intro i
  by_cases h : live L c i = 1
  · have hq := live_pair h b hb
    have ht : (edges L (put c i none) i).length ≠ 4 := by
      intro e
      simp [live,e] at h
    simp [ex,ht,h,hq]
  · have hr := live_bit L c i
    rw [show live L c i = 0 by omega]
    unfold ex; split <;> simp <;> split <;> simp

theorem light_count (h : Double L) (c : Window d) (hn : (units L c).length = 2) :
    count L c ≤ prodN (units L c) := by
  apply sumI_mono; intro i
  by_cases he : live L c i = 1
  · rw [he]
    obtain ⟨p,v,hp,hz,ho,rfl⟩ := parent he
    rw [child_edges L p hz i hp] at hn ⊢
    exact Nat.le_of_eq (productive_at_two _ _ (edge_pair L p i) (even_degrees h p hz i hp) ho v hn).symm
  have := live_bit L c i
  omega

def tagn (j : Fin d) (u : Fin 3) (b : Box d) := 1 - (axis b j).hit u

private theorem omit_mass (E : List (Box d)) (j : Fin d) (v u : Fin 3) (ne : v ≠ u)
    (hp : ∀ b ∈ E, isPair (axis b j) = 1) :
    total (sliceEdges E j v) (tagn j u) + (sliceEdges E j u).length = E.length := by
  induction E with
  | nil => rfl
  | cons b E ih =>
    have h := ih (fun a ha => hp a (List.mem_cons_of_mem b ha))
    have hb := hp b List.mem_cons_self
    cases e : axis b j with
    | one x => simp [e,isPair] at hb
    | omitOne x =>
      by_cases hx : u = x
      · subst x
        simp [sliceEdges,tagn,e,Side.hit,ne] at h ⊢
        omega
      · by_cases hv : v = x <;> simp [sliceEdges,tagn,e,Side.hit,hx,hv] at h ⊢ <;> omega

theorem tag_odd (h : Double L) {j : Fin d} {c : Window d} (u : Fin 3)
    (ne : axis c j ≠ some u) (e : live L c j = 1) :
    total (units L c) (tagn j u) % 2 = 1 := by
  obtain ⟨p,v,hp,hz,ho,rfl⟩ := parent e
  rw [child_axis] at ne
  have hn : v ≠ u := fun ht => ne (congrArg some ht)
  rw [child_edges L p hz j hp]
  have ht := omit_mass _ _ _ _ hn (edge_pair L p j)
  have hu := even_degrees h p hz j hp u
  omega

theorem weighted_degrees (E : List (Box d)) (i : Fin d)
    (hp : ∀ b ∈ E, isPair (axis b i) = 1) (f : Box d → Nat) :
    (sum3 (fun v => total (sliceEdges E i v) f) = 2 * total E f) ∧
    ∀ v, total (sliceEdges E i v) f ≤ total E f := by
  induction E with
  | nil => simp [sum3,sliceEdges]
  | cons b E ih =>
    obtain ⟨h,hu⟩ := ih (fun a ha => hp a (List.mem_cons_of_mem b ha))
    have hb := hp b List.mem_cons_self
    constructor
    · cases e : axis b i with
      | one x => simp [e,isPair] at hb
      | omitOne v =>
        have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases this with rfl|rfl|rfl <;> simp [sum3,sliceEdges,e,Side.hit] at h ⊢ <;> omega
    · intro v
      specialize hu v
      simp only [sliceEdges,List.filter_cons,total_cons] at hu ⊢
      split <;> (try simp only [total_cons]) <;> omega

/-- Not all three children of an empty parent can be live in one
common transverse direction. No small-dimension assumptions. -/
theorem transverse (h : Double L) (c : Window d) (i j : Fin d) (hne : i ≠ j)
    (hi : axis c i = none) (hz : units L c = []) :
    ¬ (live L (child c i 0) j = 1 ∧ live L (child c i 1) j = 1 ∧ live L (child c i 2) j = 1) := by
  obtain ⟨u,hu⟩ : ∃ u : Fin 3, axis c j ≠ some u := by
    by_cases he : axis c j = some 0
    · exact ⟨1,by simp [he]⟩
    exact ⟨0,he⟩
  have hw := (weighted_degrees _ _ (edge_pair L c i) (tagn j u)).1
  have test (v : Fin 3) := tag_odd h (j := j) (c := child c i v) u
    (by rw [child,axis_put_other _ i j _ hne]; exact hu)
  rintro ⟨h0,h1,h2⟩
  have t0 := test 0 h0
  have t1 := test 1 h1
  have t2 := test 2 h2
  rw [child_edges L c hz i hi] at t0 t1 t2
  simp only [sum3] at hw
  omega

end Ternary.Chart.Pine
