import Ternary.DotterelGrid

namespace Ternary.Dotterel
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {α β γ : Type} {d n m r q k : Nat}
open Plover Heron Brant Cormorant

/-! Use an opposite omission at every requested child, including heavy children. -/

section
section
/-- A list interface to the same unweighted axis sum as in the window budget. -/
def dirs : (d : Nat) → List (Fin d)
  | 0 => []
  | n+1 => 0 :: (dirs n).map Fin.succ

theorem dir_size (d : Nat) : (dirs d).length=d := by
  induction d <;> simp [dirs, *]

theorem dir_sum (f : Fin d → Nat) : total (dirs d) f=sumI f := by
  induction d with
  | zero => rfl
  | succ n ih => rw [dirs,total_cons,map_sum,ih,sumI]

def peak : List α → (α → Nat) → Nat
  | [],_ => 0
  | a::x,f => max (f a) (peak x f)

theorem peak_le {X : List α} (f : α → Nat) {a : α} (ha : a ∈ X) :
    f a ≤ peak X f := by
  induction X with
  | nil => contradiction
  | cons b X ih =>
    rw [peak]
    rcases List.mem_cons.mp ha with rfl|h
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem peak_witness {X : List α} (f : α → Nat) (h : 0<peak X f) :
    ∃ a ∈ X, peak X f=f a := by
  induction X with
  | nil => simp [peak] at h
  | cons b X ih =>
    rw [peak] at h ⊢
    by_cases g : peak X f≤f b
    · exact ⟨b,by simp,Nat.max_eq_left g⟩
    obtain ⟨a,ha,he⟩ := ih (by omega)
    exact ⟨a,List.mem_cons_of_mem _ ha,(Nat.max_eq_right (by omega)).trans he⟩
end

section
open Pine
variable {L : List (Box d)} {c : Window d} {b e : Box d}

def Varies (L : List (Box d)) (c : Window d) (b e : Box d) (i : Fin d) :=
  tick L c i=1 ∧ omission (axis b i)≠omission (axis e i)

noncomputable def spanAt (L : List (Box d)) (c : Window d) (a : Box d × Box d) :=
  total (dirs d) (fun i => test (Varies L c a.1 a.2 i))

noncomputable def spreadAt (L : List (Box d)) (c : Window d) :=
  peak (product (units L c) (units L c)) (spanAt L c)

theorem mark_data (m : b ∈ units L c) : b ∈ L ∧ vol c b=1 :=
  ⟨(List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩

theorem opposite (h : Double L) (_he : e ∈ units L c) (i : Fin d) (a : tick L c i=1) :
    ∃ b ∈ units L c, Varies L c b e i := by
  have hl := tick_live a
  obtain ⟨y,hy⟩ := Auk.letter hl
  obtain ⟨u,uy,ue⟩ := spare y (omission (axis e i))
  have tag := tag_odd h u (by rw [hy]; exact fun p => uy (Option.some.inj p).symm) hl
  apply Classical.byContradiction
  intro neg
  have eq : total (units L c) (tagn i u)=total (units L c) (fun _ => 0) := by
    apply equal_on
    intro b hb
    have same : omission (axis b i)=omission (axis e i) := by
      apply Classical.byContradiction
      exact fun hn => neg ⟨b,hb,a,hn⟩
    have hn : omission (axis b i)≠u := fun g => ue (same.symm.trans g)
    have hp := live_pair hl b hb
    unfold tagn
    cases q : axis b i with
    | one _ => simp [q,isPair] at hp
    | omitOne z =>
      have eu : z≠u := by simpa [q,omission] using hn
      simp [Side.hit,Ne.symm eu]
  rw [eq,total_const,Nat.zero_mul] at tag
  contradiction

theorem first_pair (h : Double L) (he : e ∈ units L c) :
    degree L c ≤ countAt L c*spreadAt L c := by
  have per (i : Fin d) : tick L c i ≤
      total (units L c) (fun b => test (Varies L c b e i)) := by
    by_cases h1 : tick L c i=1
    · obtain ⟨b,hb,v⟩ := opposite h he i h1
      rw [h1,←yes v]
      exact total_at (fun b => test (Varies L c b e i)) hb
    have := tick_le L c i
    omega
  have g := total_le (dirs d) _ _ (fun i _ => per i)
  rw [dir_sum,transpose] at g
  apply Nat.le_trans g
  unfold countAt
  rw [Nat.mul_comm,←total_const]
  apply total_le
  intro b hb
  exact peak_le (spanAt L c) ((product_mem b e _ _).mpr ⟨hb,he⟩)

theorem at_window (h : Double L) (c : Window d) :
    degree L c*degree L c ≤ countAt L c * (d*spreadAt L c) := by
  by_cases hz : degree L c=0
  · simp [hz]
  have pos := supported h c (Nat.pos_of_ne_zero hz)
  obtain ⟨e,he⟩ : ∃ e, e ∈ units L c := by
    unfold countAt at pos
    cases q : units L c with
    | nil => rw [q] at pos; simp at pos
    | cons y l => exact ⟨y,by simp⟩
  exact Nat.le_trans (Nat.mul_le_mul (first_pair h he) (degree_cap L c)) (by
    rw [Nat.mul_assoc,Nat.mul_comm (spreadAt L c)]; exact Nat.le_refl _)

theorem window_pairs (h : Double L) :
    (Brant.tally (degree L))^2 ≤ mass L * (d*Brant.tally (spreadAt L)) := by
  have a := (sites d).squared (degree L) (countAt L)
    (fun c => d*spreadAt L c) 1
    (fun x y => cross _ _ _ _ _ _ (at_window h x) (at_window h y))
  rw [Nat.one_mul,(sites d).mul] at a
  exact a

theorem spread_witness {v : Window d} (h : 0<spreadAt L v) :
    ∃ b ∈ units L v, ∃ e ∈ units L v, spreadAt L v=spanAt L v (b,e) := by
  obtain ⟨⟨b,e⟩,m,g⟩ := peak_witness (spanAt L v) h
  obtain ⟨hb,he⟩ := (product_mem _ _ _ _).mp m
  exact ⟨b,hb,e,he,g⟩

theorem spread_support {v : Window d} (h : 0<spreadAt L v) : 1≤countAt L v := by
  obtain ⟨b,hb,_⟩ := spread_witness h
  exact List.length_pos_iff.mpr (fun e => by rw [e] at hb; contradiction)
end
end

/-! Switch to the omissions of one mark and keep the other mark. -/

section
section
open Pine
variable {L : List (Box d)} {c : Window d} {b e : Box d} {t : List (Fin d)}

/-- A marked target with a conflict and a simultaneous source of all requests. -/
def Ready (L : List (Box d)) (y : Window d) (t : List (Fin d)) :=
  1 ≤ countAt L y ∧ Conflict L y t ∧
  ∃ x, shares t y x ∧ ∀ i ∈ t, tick L x i=1

theorem redirect (hb : b ∈ units L c) (he : e ∈ units L c)
    (z : ∀ i ∈ t, Varies L c b e i) :
    ∃ y, shares t c y ∧ Ready L y t := by
  let y := stamp t c (label b)
  have sh : shares t c y := stamp_shares t c (label b)
  have read (i : Fin d) (hi : i ∈ t) : axis y i=some (omission (axis b i)) := by
    unfold y; rw [read_stamp,ite_eq_left hi,read_label]
  have h₁ := mark_data hb
  have h₂ := mark_data he
  have em : e ∈ units L y := by
    apply recorded h₂.1
    apply carry_mark sh h₂.2
    intro i hi
    rw [read i hi,pair_cut _ _ (live_pair (tick_live (z i hi).1) e he)]
    exact Ne.symm (z i hi).2
  have pos : 1≤countAt L y := List.length_pos_iff.mpr fun eq => by
    rw [eq] at em
    contradiction
  exact ⟨y,sh,pos,⟨b,h₁.1,⟨c,sh.symm,h₁.2⟩,fun i hi =>
    ⟨read _ hi,live_pair (tick_live (z i hi).1) b hb⟩⟩,c,sh.symm,fun i hi => (z i hi).1⟩

theorem depart (hb : b ∈ units L c) (he : e ∈ units L c)
    (t : List (Fin d)) :
    test (∀ i ∈ t, Varies L c b e i) ≤ sweep t (fun y => test (Ready L y t)) c := by
  by_cases h : ∀ i ∈ t, Varies L c b e i
  · obtain ⟨y,sh,m⟩ := redirect hb he h
    rw [yes h,←yes m]
    exact resample sh (fun v => test (Ready L v t))
  rw [no h]; exact Nat.zero_le _

noncomputable def tickets (L : List (Box d)) (r : Nat) (y : Window d) :=
  amount (dirs d) r (Ready L y)

noncomputable def arrays (L : List (Box d)) (r q : Nat) (y : Window d) :=
  blocks (dirs d) r q (Ready L y)

theorem depart_all (L : List (Box d)) (x : Window d) (hr : 0<r) :
    (spreadAt L x)^r ≤
    total (sample r (dirs d)) (fun t => sweep t (fun y => test (Ready L y t)) x) := by
  by_cases h : spreadAt L x=0
  · rw [h,Nat.zero_pow hr]; exact Nat.zero_le _
  obtain ⟨b,hb,e,he,w⟩ := spread_witness (Nat.pos_of_ne_zero h)
  rw [w]
  change (total (dirs d) (fun i => test (Varies L x b e i)))^r ≤ _
  rw [←all_draws]
  exact total_le _ _ _ (fun t _ => depart hb he t)

theorem transported (L : List (Box d)) (hr : 0<r) :
    Brant.tally (fun x => (spreadAt L x)^r) ≤ 4^r*Brant.tally (tickets L r) := by
  let X := sample r (dirs d)
  let f : List (Fin d) → Weight d := fun t y => test (Ready L y t)
  apply Nat.le_trans (show Brant.tally (fun x => (spreadAt L x)^r) ≤
      Brant.tally (fun x => total X (fun t => sweep t (f t) x)) from
        census_mono 1 1 (fun x => depart_all L x hr))
  change _ ≤ 4^r*Brant.tally (fun y => total X (fun t => f t y))
  rw [tally_sum X (fun t => sweep t (f t)),tally_sum X f,←total_scale]
  apply total_le
  intro t ht
  unfold Brant.tally
  rw [uniform_sweep,sample_len ht]
  exact Nat.le_refl _

theorem ticket_support {v : Window d} (hp : 0<tickets L r v) : 1≤countAt L v := by
  apply Classical.byContradiction
  intro hn
  have e : tickets L r v=total (sample r (dirs d)) (fun _ => 0) :=
    equal_on _ (fun _ _ => no (fun m => hn m.1))
  rw [e,total_const,Nat.zero_mul] at hp; omega

theorem volume (L : List (Box d)) (r : Nat) (hd : 0<d) (hq : 0<q) :
    d^(q*r) * Brant.tally (fun v => tickets L r v ^ (q^r)) ≤
      (d^r)^(q^r)*Brant.tally (arrays L r q) := by
  unfold Brant.tally
  rw [←census_mul,←census_mul]
  apply census_mono
  intro v
  have a := supersaturation (dirs d) (Ready L v) r (by rw [dir_size]; exact hd) hq
  rw [dir_size] at a
  exact a
end
end

end Ternary.Dotterel
