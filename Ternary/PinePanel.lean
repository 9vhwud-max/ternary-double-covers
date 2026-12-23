import Ternary.PineTuran
import Ternary.PineWalk

/-! The graph of the possible inverse square moves has no clique of order four. -/
namespace Ternary.Chart.Pine
open Lower Cube
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)}

open Square

def arm (L : List (Box d)) (p : Box d) (w : Window d) (i j : Fin d) : Prop :=
  4 ≤ (units L w).length ∧ (edges L (put w i none) i).length = 4 ∧
  isPair (axis p i) = 1 ∧
  (units L (child w i (away (axis p i)))).length = 2 ∧
  (∀ a ∈ units L (flip p w i), axis a i = axis p i) ∧
  good L (flip p w i) j = 1

noncomputable def link (L : List (Box d)) (p : Box d) (w : Window d) (i j : Fin d) : Nat := by
  classical
  exact if i ≠ j ∧ arm L p w i j ∧ arm L p w j i then 1 else 0

theorem link_iff {p : Box d} {w : Window d} {i j : Fin d} :
    0 < link L p w i j ↔ i ≠ j ∧ arm L p w i j ∧ arm L p w j i := by unfold link; split <;> simp_all

theorem link_bit (L : List (Box d)) (p : Box d) (w : Window d) (i j : Fin d) :
    link L p w i j ≤ 1 := by unfold link; split <;> omega

theorem link_symm (L : List (Box d)) (p : Box d) (w : Window d) (i j : Fin d) :
    link L p w i j = link L p w j i := by
  have := link_bit L p w i j
  have := link_bit L p w j i
  have h : 0 < link L p w i j ↔ 0 < link L p w j i := by
    rw [link_iff,link_iff]
    exact ⟨fun ⟨a,b,c⟩ => ⟨Ne.symm a,c,b⟩,fun ⟨a,b,c⟩ => ⟨Ne.symm a,c,b⟩⟩
  omega

variable {p : Box d} {w : Window d} {i j : Fin d}

private theorem step (h : Double L) (c : Window d) (i j : Fin d) (hne : i ≠ j)
    (b p : Box d) (hu : units L c = [b,p] ∨ units L c = [p,b])
    (hi : good L c i = 1) (hj : good L c j = 1)
    (hij : good L (flip b c i) j = 1) (hji : good L (flip b c j) i = 1) :
    arm L p (flip p (flip p c i) j) i j := by
  obtain ⟨n,e,s,-,t,a⟩ := full_panel h c i j hne b p hu hi hj hij hji
  refine ⟨n,e,s,t,a,?_⟩
  rw [flip_comm p c i j, flip_back, good_flip, hj]

private theorem move (hp : p ∈ units L w) (i : Fin d) :
    p ∈ units L (flip p w i) := by
  have := List.mem_filter.mp hp
  exact List.mem_filter.mpr ⟨this.1, by simpa only [vol_flip] using this.2⟩

private theorem mate (h : Double L) (hp : p ∈ units L w) (e : arm L p w i j) :
    ∃ a ∈ units L (flip p w i), a ≠ p := by
  have hr := good_prod h _ _ e.2.2.2.2.2
  have hx := move hp i
  generalize units L (flip p w i) = U at hr hx ⊢
  unfold prodAt at hr
  split at hr
  · next a b =>
    have hab : a ≠ b := by
      intro ab
      subst b
      cases ho : axis a j <;> simp [ho,diff] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨b,by simp, Ne.symm hab⟩
    · exact ⟨a,by simp, hab⟩
  · contradiction

private theorem partner (h : Double L) (hp : p ∈ units L w) (e : arm L p w i j)
    {a : Box d} (ha : a ∈ units L (flip p w i)) (ne : a ≠ p) :
    axis a j ≠ axis p j ∧ a ∈ units L (child w j (away (axis p j))) := by
  have hd := labels (good_prod h _ _ e.2.2.2.2.2) (move hp i) ha (Ne.symm ne)
  have he := e.2.2.2.2.1 a ha
  have hx : a ∈ units L w := by
    have hr := move ha i
    have hc : flip a (flip p w i) i = w := by
      conv => lhs; unfold flip; rw [he]
      exact flip_back p w i
    rwa [hc] at hr
  refine ⟨?_, to_child _ _ _ hx _ (mutual_hit hd).2.2.1⟩
  intro eq
  rw [eq] at hd
  cases ho : axis p j <;> simp [ho,diff] at hd

private theorem different (h : Double L) (hp : p ∈ units L w) (e : arm L p w i j)
    (f : arm L p w j i) {a b : Box d}
    (ha : a ∈ units L (flip p w i)) (ne : a ≠ p) (hb : b ∈ units L (flip p w j)) :
    a ≠ b := by
  intro eq
  subst b
  exact (partner h hp e ha ne).1 (f.2.2.2.2.1 a hb)

theorem no_four (h : Double L) (hp : p ∈ units L w) (i j k l : Fin d)
    (ij : 0 < link L p w i j) (ik : 0 < link L p w i k) (il : 0 < link L p w i l)
    (jk : 0 < link L p w j k) (jl : 0 < link L p w j l) (kl : 0 < link L p w k l) :
    False := by
  obtain ⟨-,e,e'⟩ := link_iff.mp ij
  obtain ⟨-,-,f⟩ := link_iff.mp ik
  obtain ⟨-,-,g⟩ := link_iff.mp il
  obtain ⟨a,ha,na⟩ := mate h hp e'
  obtain ⟨b,hb,nb⟩ := mate h hp f
  obtain ⟨c,hc,nc⟩ := mate h hp g
  have ma := (partner h hp e' ha na).2
  have mb := (partner h hp f hb nb).2
  have mc := (partner h hp g hc nc).2
  have ab := different h hp (link_iff.mp jk).2.1 (link_iff.mp jk).2.2 ha na hb
  have ac := different h hp (link_iff.mp jl).2.1 (link_iff.mp jl).2.2 ha na hc
  have bc := different h hp (link_iff.mp kl).2.1 (link_iff.mp kl).2.2 hb nb hc
  have hn := e.2.2.2.1
  generalize units L (child w i (away (axis p i))) = U at hn ma mb mc
  cases U with
  | nil => contradiction
  | cons x U =>
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj hn)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma mb mc
    grind

theorem rect_link (h : Double L) (c : Window d) (i j : Fin d) (hne : i ≠ j)
    (b p : Box d) (hu : units L c = [b,p] ∨ units L c = [p,b]) :
    rectangle L b c i j ≤ link L p (flip p (flip p c i) j) i j := by
  have ha := good_bit L c i
  have hb := good_bit L c j
  have hc := good_bit L (flip b c i) j
  have hd := good_bit L (flip b c j) i
  unfold rectangle
  by_cases hi : good L c i = 0
  · simp [hi]
  by_cases hj : good L c j = 0
  · simp [hj]
  by_cases hij : good L (flip b c i) j = 0
  · simp [hij]
  by_cases hji : good L (flip b c j) i = 0
  · simp [hji]
  have e := step h c i j hne b p hu (by omega) (by omega) (by omega) (by omega)
  have f := step h c j i (Ne.symm hne) b p hu (by omega) (by omega) (by omega) (by omega)
  rw [flip_comm p c j i] at f
  have hs := link_iff.mpr ⟨hne,e,f⟩
  rw [show good L c i = 1 by omega, show good L c j = 1 by omega,
      show good L (flip b c i) j = 1 by omega,show good L (flip b c j) i = 1 by omega]
  exact hs

end Ternary.Chart.Pine
