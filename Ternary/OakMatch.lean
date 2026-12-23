import Ternary.OakLook
import Ternary.BirchStability

/-! A matching surcharge that also applies to residue-two covers in any dimension. -/
namespace Ternary.Oak
open Lower Chart Joint Support Xylem Wren Mallow Nettle
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

open Birch
variable {d : Nat} {L : List (Box d)}

private theorem core3 {L : List (Box d)} (h : Modular L) (ha : C L 0 = 0) (hb : C L 1 = 3) :
    ∃ s, Xi L s = 3 ∧ ∀ i, i ≠ s → Xi L i = 0 := by
  have sum : sumI (Xi L) = 3 := by rw [sum_Xi,hb]
  have pos : ∃ s, Xi L s ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    have he : Xi L = (fun _ => 0) := funext (fun i => Classical.byContradiction (fun hf => hn ⟨i,hf⟩))
    rw [he,sumI_zero] at sum
    contradiction
  obtain ⟨s,hs⟩ := pos
  have ns := not_one h ha s
  have off (i : Fin d) (hi : i ≠ s) : Xi L i = 0 := by
    have le : Xi L s + Xi L i ≤ sumI (Xi L) := by
      have he := sumI_mono (fun j => show Xi L s * (if j=s then 1 else 0) +
          Xi L i * (if j=i then 1 else 0) ≤ Xi L j by
        by_cases e : j=i
        · simp [e,hi]
        · by_cases f : j=s <;> simp [e,f,Ne.symm hi])
      simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using he
    have := not_one h ha i
    omega
  have he : Xi L = fun j => Xi L s * (if j=s then 1 else 0) := by
    funext j; by_cases e : j=s
    · simp [e]
    · simp [e,off j e]
  rw [he,sumI_mul,sumI_delta,Nat.mul_one] at sum
  exact ⟨s,sum,off⟩

private theorem one_ne (h : Modular L) (ha : C L 0=0) (i : Fin d) (hi : Xi L i=0)
    (j : Fin d) (v : Fin 3) : Y L i j v ≠ 1 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d => exact nonunit h i j v (by have := one_cut L i v; omega)

private theorem oddSum (h : Modular L) (ha : C L 0=0) (i : Fin d) (hi : Xi L i=0)
    (v : Fin 3) : sumI (fun j => Y L i j v) % 2 = 1 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    have := Mallow.low (Active.Modular.restrict h i v)
    have := one_cut L i v
    rw [sumY]
    omega

private theorem toll3 (h : Modular L) (ha : C L 0=0) {i j : Fin d}
    (ne : i ≠ j) (hi : Xi L i=0) (hj : Xi L j=0) (a : arrow L i j) : 3 ≤ Xij L i j := by
  obtain ⟨v,hv⟩ := a
  have := one_ne h ha i hi j v
  have := Y_cap L i j ne v
  omega

private theorem toll4 (h : Modular L) (ha : C L 0=0) {i j : Fin d}
    (ne : i ≠ j) (hi : Xi L i=0) (hj : Xi L j=0)
    (a : arrow L i j) (b : arrow L j i) : 4 ≤ Xij L i j := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨v,hv⟩ := a
      obtain ⟨w,hw⟩ := b
      have := one_ne h ha i hi j v
      have := one_ne h ha j hj i w
      have := one_cut L i v
      exact Nettle.reverse_three h ne hi hj (v:=v) (w:=w) (by omega) (by omega) (by omega)

private theorem pointTo {L : List (Box d)} (h : Modular L) (ha : C L 0 = 0)
    {s : Fin d} (hs : Xi L s = 3) (ho : ∀ i, i ≠ s → Xi L i = 0)
    (i : Fin d) (hi : i ≠ s) :
    ∃ j, i ≠ j ∧ 3 ≤ Xij L i j ∧ (j ≠ s → arrow L i j) := by
  by_cases b : 3 ≤ Xij L i s
  · exact ⟨s,hi,b,fun h => (h rfl).elim⟩
  have v0 : ∃ v, Y L i s v % 2 ≠ 1 := by
    apply Classical.byContradiction
    intro e
    have lb (v : Fin 3) : 3 ≤ Y L i s v := by
      have ht : Y L i s v % 2 = 1 :=
        Classical.byContradiction (fun q => e ⟨v,q⟩)
      have := one_ne h ha i (ho i hi) s v
      omega
    have hy := Y_sum L i s hi
    rw [sum3] at hy
    have := lb 0
    have := lb 1
    have := lb 2
    omega
  obtain ⟨v,hv⟩ := v0
  obtain ⟨j,hj⟩ := find_odd _ (oddSum h ha i (ho i hi) v)
  have js : j ≠ s := by intro e; subst j; contradiction
  have ij : i ≠ j := by intro e; subst j; simp [Y,total_const] at hj
  have p : arrow L i j := ⟨v,hj⟩
  exact ⟨j,ij,toll3 h ha ij (ho i hi) (ho j js) p,fun _ => p⟩

theorem getMatching (h : Modular L) (ha : C L 0 = 0) (hb : C L 1 = 3) :
    ∃ (s : Fin d) (f : Fin d → Fin d), Charged L s f := by
  obtain ⟨s,hs,ho⟩ := core3 h ha hb
  have seek (i : Fin d) :
      ∃ j, (i=s → j=s) ∧ (i≠s → i≠j ∧ 3 ≤ Xij L i j ∧ (j≠s → arrow L i j)) := by
    by_cases hi : i = s
    · exact ⟨s,fun _ => rfl,fun hn => (hn hi).elim⟩
    · obtain ⟨j,hj⟩ := pointTo h ha hs ho i hi
      exact ⟨j,fun e => (hi e).elim,fun _ => hj⟩
  let g (i : Fin d) := Classical.choose (seek i)
  have spec (i : Fin d) := Classical.choose_spec (seek i)
  change ∀ i, (i=s → g i=s) ∧
    (i≠s → i≠g i ∧ 3 ≤ Xij L i (g i) ∧ (g i≠s → arrow L i (g i))) at spec
  have task (i j : Fin d) (hp : pick s g i j ≠ 0) :
      i ≠ s ∧ j = g i ∧ i ≠ j ∧ 3 ≤ Xij L i j ∧ (j ≠ s → arrow L i j) := by
    have hi : i ≠ s := by intro e; simp [pick,e] at hp
    have hj : j = g i := by
      apply Classical.byContradiction; intro e; simp [pick,e] at hp
    subst j
    exact ⟨hi,rfl,(spec i).2 hi⟩
  refine ⟨s,g,hs,ho,(spec s).1 rfl,fun i hi => ?_,?_⟩
  · exact ⟨((spec i).2 hi).1,((spec i).2 hi).2.1⟩
  intro i j
  have one (i j : Fin d) : pick s g i j ≤ 1 := by unfold pick; grind
  have := one i j
  have := one j i
  unfold Birch.bill spill
  by_cases a : pick s g i j = 0
  · by_cases b : pick s g j i = 0
    · omega
    · have t := (task j i b).2.2.2.1
      rw [Xij_symm] at t; omega
  · obtain ⟨hi,_,ij,c,p⟩ := task i j a
    by_cases b : pick s g j i = 0
    · omega
    obtain ⟨hj,_,_,_,q⟩ := task j i b
    have := toll4 h ha ij (ho i hi) (ho j hj) (p hj) (q hi)
    omega

private theorem transposeSum {m : Nat} (a : Fin d → Fin m → Nat) :
    sumI (fun i => sumI (a i)) = sumI (fun j => sumI (fun i => a i j)) := by
  induction d with
  | zero => simp [sumI,sumI_zero]
  | succ d ih =>
    rw [sumI,ih (fun i => a i.succ)]
    conv => rhs; arg 1; ext j; rw [sumI]
    rw [sumI_add]

private theorem noSpill {s : Fin d} {f : Fin d → Fin d}
    (t : Charged L s f) (eq : C L 2 = 2*(d-1)) : (d-1)%2=0 := by
  have bound := t.strays
  have symm (i j) : pick s f i j = pick s f j i := by
    have := sumI_ge (fun k => sumI (spill s f k)) i
    have := sumI_ge (fun k => sumI (spill s f k)) j
    have := sumI_ge (spill s f i) j
    have := sumI_ge (spill s f j) i
    unfold spill at *
    omega
  let upper (i j : Fin d) := if i < j then pick s f i j else 0
  have off (i) : pick s f i i = 0 := by
    by_cases e : i=s
    · simp [pick,e]
    · simp [pick,e,(t.chosen i e).1]
  have sep (i j) : pick s f i j = upper i j + upper j i := by
    unfold upper
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · simp [show i < j from h,show ¬j<i by omega]
    · have : i=j := Fin.ext h
      simp [this,off]
    · simp [show j < i from h,show ¬i<j by omega,symm i j]
  have n := amount s f
  simp only [show pick s f = (fun i j => upper i j + upper j i) from funext
    (fun i => funext (sep i)),sumI_add,← transposeSum upper] at n
  omega

theorem surcharge (h : Modular L) (ha : C L 0=0) (hb : C L 1=3) :
    2*(d-1)+(d-1)%2 ≤ C L 2 := by
  obtain ⟨s,f,t⟩ := getMatching h ha hb
  have := t.strays
  have := noSpill t
  omega

end Ternary.Oak
