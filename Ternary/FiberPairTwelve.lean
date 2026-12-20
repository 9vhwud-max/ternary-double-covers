import Ternary.FiberPairWeight

/-! A balanced twelve-word family cannot have all line scores equal to 42.
Each third word must separate a fixed pair in a coordinate where that
pair differs. Four words per letter force distance at least three. -/
namespace Ternary.FiberPair
open Lower Chart
variable {I : Ax} {L G : Fam} {p q : W} {i : Nat}

private theorem transpose_sum {α β : Type} (A : List α) (B : List β)
    (f : α → β → Nat) :
    total A (fun a => total B (f a)) = total B (fun b => total A (fun a => f a b)) := by
  induction A with
  | nil => simp [total_const]
  | cons a l ih => simp only [total_cons,total_plus,ih]

private theorem freq_letter (L : Fam) (i : Nat) (u : Fin 3) :
    total L (fun p => if u = p i then 1 else 0) = size L i u := by
  induction L with
  | nil => rfl
  | cons p l ih =>
    by_cases e : p i = u
    · simp [size,part] at ih
      simp [size,part,e,ih,Nat.add_comm]
    · simp [size,part] at ih
      simp [size,part,e,Ne.symm e,ih]

private def dif (p q : W) (i : Nat) := if p i = q i then 0 else 1
private def eqn (p q : W) (i : Nat) := if p i = q i then 1 else 0

private def separate (p q r : W) (i : Nat) :=
  if p i ≠ q i ∧ p i ≠ r i ∧ q i ≠ r i then 1 else 0

private theorem avoid (p q r : W) (h : total I (separate p q r) = 0) :
    ∃ x, hitOn I p x = 1 ∧ hitOn I q x = 1 ∧ hitOn I r x = 1 := by
  have local_ok (i) (hi : i ∈ I) : separate p q r i = 0 := by
    have e := (List.singleton_sublist.mpr hi).exists_perm_append
    obtain ⟨J,e⟩ := e
    rw [total_perm e] at h
    simp only [List.singleton_append,total_cons] at h
    omega
  let x : W := fun i => if p i ≠ 0 ∧ q i ≠ 0 ∧ r i ≠ 0 then 0 else
    if p i ≠ 1 ∧ q i ≠ 1 ∧ r i ≠ 1 then 1 else 2
  have safe (i) (hi : i ∈ I) : p i ≠ x i ∧ q i ≠ x i ∧ r i ≠ x i := by
    have h := local_ok i hi
    unfold separate at h
    have lemma3 : ∀ a b c : Fin 3, (if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0 : Nat) = 0 →
        let z : Fin 3 := if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 then 1 else 2
        a ≠ z ∧ b ≠ z ∧ c ≠ z := by decide
    exact lemma3 _ _ _ h
  have one (b : W) (e : ∀ i ∈ I, b i ≠ x i) : hitOn I b x = 1 := by
    clear h local_ok safe
    induction I with
    | nil => rfl
    | cons i J ih =>
      rw [hitOn,ite_eq_right (e i List.mem_cons_self)]
      exact ih (fun j hj => e j (List.mem_cons_of_mem i hj))
  exact ⟨x,one p (fun i h => (safe i h).1),one q (fun i h => (safe i h).2.1),
    one r (fun i h => (safe i h).2.2)⟩

private theorem distance (h : Valid I L) (hm : L.length = 12)
    (hall : ∀ i ∈ I, ∀ u, size L i u = 4) (s : [p,q].Sublist L) :
    3 ≤ total I (dif p q) := by
  obtain ⟨R,e⟩ := s.exists_perm_append
  change L.Perm (p::q::R) at e
  have len := e.length_eq
  simp only [List.length_cons] at len
  have required (r) (hr : r ∈ R) : 1 ≤ total I (separate p q r) := by
    by_cases z : total I (separate p q r) = 0
    · obtain ⟨x,hp,hq,hr'⟩ := avoid p q r z
      obtain ⟨S,es⟩ := (List.singleton_sublist.mpr hr).exists_perm_append
      have t := h x
      unfold freq at t
      rw [total_perm e] at t
      simp only [total_cons,hp,hq] at t
      rw [total_perm es] at t
      simp only [List.singleton_append,total_cons,hr'] at t
      omega
    omega
  have cap (i) (hi : i ∈ I) :
      total R (fun r => separate p q r i) ≤ 4 * dif p q i := by
    by_cases eq : p i = q i
    · simp [separate,eq,total_const]
    have choose : ∀ a b : Fin 3, a ≠ b → ∃ u, ∀ t, a ≠ t → b ≠ t → u = t := by decide
    obtain ⟨u,hu⟩ := choose _ _ eq
    have b := total_le R (fun r => separate p q r i) (fun r => if u = r i then 1 else 0) (by
      intro r _
      unfold separate
      split
      · next e => rw [ite_eq_left (hu _ e.2.1 e.2.2)]; decide
      · exact Nat.zero_le _)
    have t := freq_letter L i u
    rw [hall i hi u,total_perm e,total_cons,total_cons] at t
    simp only [dif,eq,ite_false,Nat.mul_one]
    omega
  have lo := total_le R (fun _ => 1) _ required
  rw [total_const,Nat.one_mul,transpose_sum R I (fun r => separate p q r)] at lo
  have up := total_le I _ _ cap
  rw [total_scale] at up
  omega

private theorem match_count (I : Ax) (p q : W) :
    total I (dif p q) + total I (eqn p q) = I.length := by
  induction I with
  | nil => rfl
  | cons i J ih =>
    rw [total_cons,total_cons,List.length_cons]
    by_cases e : p i=q i <;> simp only [dif,eqn,e,ite_true,ite_false] at * <;> omega

private theorem overlap_match (hd : I.Nodup) (p q : W) :
    overlapN I p q = 2 ^ total I (eqn p q) := by
  induction I with
  | nil => rfl
  | cons i J ih =>
    rw [ov_cons hd,ih (List.nodup_cons.mp hd).2,total_cons,Nat.pow_add]
    by_cases e : p i=q i <;> simp [eqn,e]

private def massEq (I : Ax) (L : Fam) :=
  total L (fun p => total L (fun q => total I (eqn p q)))

private theorem pairs_sum (hd : I.Nodup) (he : I.length = 4)
    (bound : ∀ a b, [a,b].Sublist G → 3 ≤ total I (dif a b)) :
    total G (fun a => total G (overlapN I a)) =
      G.length * G.length + massEq I G + 11*G.length := by
  induction G with
  | nil => simp [massEq]
  | cons p G ih =>
    have recG := ih (fun a b s => bound a b (s.cons p))
    have row (b) (hb : b ∈ G) :
        overlapN I p b = 1 + total I (eqn p b) ∧
        overlapN I b p = 1 + total I (eqn b p) := by
      have x := bound p b ((List.singleton_sublist.mpr hb).cons_cons p)
      have s := match_count I p b
      have symm : eqn b p = eqn p b := by funext i; simp [eqn,eq_comm]
      rw [overlap_match hd,overlap_match hd,symm]
      rcases (show total I (eqn p b) = 0 ∨ total I (eqn p b) = 1 by omega) with u|u <;>
        rw [u] <;> decide
    have r : total G (overlapN I p) = total G (fun b => 1 + total I (eqn p b)) :=
      congrArg List.sum (List.map_congr_left (fun b hb => (row b hb).1))
    have c : total G (fun b => overlapN I b p) = total G (fun b => 1 + total I (eqn b p)) :=
      congrArg List.sum (List.map_congr_left (fun b hb => (row b hb).2))
    rw [total_plus,total_const] at r c
    have diag : total I (eqn p p) = 4 := by
      unfold eqn
      simp [total_const,he]
    unfold massEq at *
    simp only [total_cons,total_plus,r,c,diag,ov_self hd,he,List.length_cons,
      Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega


private theorem column_eq (G : Fam) (i : Nat) :
    total G (fun p => total G (fun q => eqn p q i)) =
      sum3 (fun v => size G i v * size G i v) := by
  have e (p : W) : total G (fun q => eqn p q i) = size G i (p i) := freq_letter G i _
  simp only [e]
  rw [split3 _ G i]
  have cl (v : Fin 3) : total (part G i v) (fun p => size G i (p i)) =
      size G i v * size G i v := by
    have same : total (part G i v) (fun p => size G i (p i)) =
        total (part G i v) (fun _ => size G i v) := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      have h : p i = v := by simpa using (List.mem_filter.mp hp).2
      rw [h]
    rw [same,total_const]; rfl
  simp only [sum3,cl]

private theorem square_six (a b c : Nat)
    (ha : 1 ≤ a ∧ a ≤ 2) (hb : 1 ≤ b ∧ b ≤ 2) (hc : 1 ≤ c ∧ c ≤ 2)
    (hz : a+b+c = 4) : a*a + b*b + c*c = 6 := by
  rcases (show (a=2 ∧ b=1 ∧ c=1) ∨ (a=1 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=1 ∧ c=2) by omega)
    with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

private theorem score_eq (he : I.length = 4) (hg : G.length = 4)
    (hs : ∀ i ∈ I, ∀ u, 1 ≤ size G i u ∧ size G i u ≤ 2) :
    massEq I G = 24 := by
  have t (i) (hi : i ∈ I) : total G (fun p => total G (fun q => eqn p q i)) = 6 := by
    rw [column_eq]
    have e := len3 G i
    simp only [sum3,hg] at e
    exact square_six _ _ _ (hs i hi 0) (hs i hi 1) (hs i hi 2) e
  have v (p : W) : total G (fun q => total I (eqn p q)) =
      total I (fun i => total G (fun q => eqn p q i)) := transpose_sum G I (eqn p)
  unfold massEq
  simp only [v]
  rw [transpose_sum G I (fun p i => total G (fun q => eqn p q i))]
  have e : total I (fun i => total G (fun p => total G (fun q => eqn p q i))) =
      total I (fun _ => 6) := congrArg List.sum (List.map_congr_left t)
  rw [e,total_const,he]

theorem no444 {I : Ax} {L : Fam} (h : Valid I L) (hd : I.Nodup) (he : I.length = 5)
    (hm : L.length = 12) (hall : ∀ i ∈ I, ∀ u, size L i u = 4)
    (ht : ∀ i ∈ I, line I L i = 42)
    (hh : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ u v,
      2 ≤ size (cut L i u) j v ∧ size (cut L i u) j v ≤ 3) : False := by
  obtain ⟨i,hi⟩ : ∃ i, i ∈ I := by
    cases I with
    | nil => contradiction
    | cons i J => exact ⟨i,List.mem_cons_self⟩
  let G := part L i 0
  let J := I.erase i
  have hj : J.length = 4 := by unfold J; rw [List.length_erase_of_mem hi,he]
  have hg : G.length = 4 := hall i hi 0
  have col (j) (m : j ∈ J) (v) : 1 ≤ size G j v ∧ size G j v ≤ 2 := by
    have mj : j ∈ I := List.mem_of_mem_erase m
    have ne : i ≠ j := by intro eq; subst j; exact hd.not_mem_erase m
    have a := hh i hi j mj ne 0 v
    have b := split (fun p => if v = p j then 1 else 0) L i 0
    rw [freq_letter,freq_letter,freq_letter,hall j mj v] at b
    unfold G
    omega
  have bound (p q) (s : [p,q].Sublist G) : 3 ≤ total J (dif p q) := by
    have x := distance h hm hall (s.trans (show G.Sublist L from List.filter_sublist))
    have sp : p i = 0 := by
      have m : p ∈ G := s.subset List.mem_cons_self
      simpa using (List.mem_filter.mp m).2
    have sq : q i = 0 := by
      have m : q ∈ G := s.subset (by simp)
      simpa using (List.mem_filter.mp m).2
    rw [total_perm (bring hi),total_cons,show dif p q i = 0 from ite_eq_left (sp.trans sq.symm),
      Nat.zero_add] at x
    exact x
  have cap (x) : freq J G x ≤ 2 := by
    have s := size_cap h hd hi x
    dsimp only at s
    unfold G J
    omega
  have e := identity (hd.erase i) G cap
  rw [pairs_sum (hd.erase _) hj bound,score_eq hj hg col] at e
  have k : single J G = 42 := ht i hi
  change single J G + (G.length * G.length + 24 + 11*G.length) = 2*(2^J.length*G.length) at e
  rw [hg,hj,k] at e
  contradiction

end Ternary.FiberPair
