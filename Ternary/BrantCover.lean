import Ternary.BrantPin

namespace Ternary.Brant
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover
open Heron Pine
open Auk

/-! Localized charges for heavy and non-clean sections. -/

section
noncomputable def test (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

theorem yes {p : Prop} (h : p) : test p=1 := by unfold test; exact ite_eq_left h
theorem no {p : Prop} (h : ¬p) : test p=0 := by unfold test; exact ite_eq_right h
theorem bit (p : Prop) : test p≤1 := by unfold test; split <;> omega

noncomputable def good (L : List (Box d)) (i j k : Fin d) (v : Window d) :=
  test (Match L v i j k)

noncomputable def ticket (L : List (Box d)) (i j k : Fin d) (v : Window d) :=
  test (Cert L v i j k)

def rain (L : List (Box d)) (i j k : Fin d) := sweep [i,j,k] (storm L)

theorem rain_count (L : List (Box d)) (i j k : Fin d) :
    tally (rain L i j k) = 64*haze L := uniform_sweep [i,j,k] _

theorem light_of_dry (h : Double L) {i j k : Fin d} (e : rain L i j k c=0)
    (v : Window d) (hv : shares [i,j,k] c v) : countAt L v ≤ 2 := by
  have hu : storm L v ≤ rain L i j k c := resample hv _
  have hr : countAt L v%2=0 := even_units h v
  unfold storm at hu
  split at hu <;> omega

theorem cert_near {i j k : Fin d} (e : Cert L c i j k) : busy L [i] c=1 := by
  obtain ⟨_,⟨x,he⟩,_⟩ := e.spoke
  unfold busy; apply ite_eq_left
  refine ⟨_,(same [i] c).update (i:=i) List.mem_cons_self (some x),?_⟩
  exact List.length_pos_iff.mp he

theorem ticket_support (L : List (Box d)) (i j k : Fin d) (v : Window d) :
    ticket L i j k v ≤ busy L [i] v := by
  unfold ticket
  by_cases e : Cert L v i j k
  · rw [yes e,cert_near e]; exact Nat.le_refl _
  rw [no e]; exact Nat.zero_le _

theorem close_bill {v : Window d} {i : Fin d} (hi : tick L v i=1)
    (route : shares (i::I) v c) (sub : J ⊆ i::I)
    (hd : ¬Clean L J c i) : bill L I i v=1 := by
  rw [bill,hi,Nat.one_mul]
  unfold busy; apply ite_eq_left
  apply Classical.byContradiction
  intro hn
  apply hd
  intro w hw hw'
  apply Classical.byContradiction
  intro he
  apply hn
  refine ⟨w,?_,he⟩
  intro j hj
  by_cases eq : i=j
  · subst j; rw [hw',axis_put_self]
  rw [axis_put_other _ _ _ _ eq]
  exact (route.trans (hw.restrict sub)) j (by simp [hj,Ne.symm eq])
end

/-! Pay for matched triples with either panel exceptions or nearby certificates. -/

section
variable {i j k : Fin d}

theorem sources (h : Double L) (u : Match L c i j k) (hf : Firm L [i,j,k] c) :
    1 ≤ reach k i (ticket L i j k) c + reach k j (ticket L j i k) c := by
  rcases near_pin h u hf with ⟨v,p,g⟩|⟨v,p,g⟩
  · have e := p.pays (ticket L i j k)
    rw [show ticket L i j k v=1 from yes g] at e
    omega
  · have e := p.pays (ticket L j i k)
    rw [show ticket L j i k v=1 from yes g] at e
    omega

theorem cover (h : Double L) (i j k : Fin d) (v : Window d) :
    good L i j k v ≤ rain L i j k v +
      bill L [j,k] i v + bill L [i,k] j v + bill L [i,j] k v +
      reach k i (ticket L i j k) v + reach k j (ticket L j i k) v := by
  unfold good
  by_cases u : Match L v i j k
  · rw [yes u]
    by_cases e : rain L i j k v=0
    · by_cases p : Clean L [i,j,k] v i
      · by_cases q : Clean L [i,j,k] v j
        · by_cases r : Clean L [i,j,k] v k
          · have hc : Firm L [i,j,k] v := by
              refine ⟨?_,light_of_dry h e⟩
              intro a ha
              simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
              rcases ha with rfl|rfl|rfl <;> assumption
            have := sources h u hc; omega
          have he := close_bill u.hk (same [k,i,j] v)
            (by intro t ht; simp at ht ⊢; grind) r
          omega
        have he := close_bill u.hj (same [j,i,k] v)
          (by intro t ht; simp at ht ⊢; grind) q
        omega
      have he := close_bill u.hi (same [i,j,k] v) (List.Subset.refl _) p
      omega
    omega
  rw [no u]; exact Nat.zero_le _

theorem fees (h : Double L) (i j k : Fin d) :
    tally (good L i j k) ≤ 64*haze L +
      tally (bill L [j,k] i) + tally (bill L [i,k] j) + tally (bill L [i,j] k) +
      4*tally (ticket L i j k) + 4*tally (ticket L j i k) := by
  have ht := census_mono 1 1 (cover h i j k)
  simp only [census_add] at ht
  apply Nat.le_trans ht
  apply Nat.add_le_add _ (reach_cost _ _ _)
  apply Nat.add_le_add _ (reach_cost _ _ _)
  rw [show census 1 1 (rain L i j k) = 64*haze L from rain_count L i j k]
  exact Nat.le_refl _
end

end Ternary.Brant
