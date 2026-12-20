import Ternary.Slice

/-! All-pair boxes encoded by their omitted letters on a list of axes.
Inactive coordinates of the words are ignored. -/
namespace Ternary.FiberPair
open Lower Chart

abbrev W := Nat → Fin 3
abbrev Fam := List W
abbrev Ax := List Nat

def put (x : W) (i : Nat) (u : Fin 3) : W := fun j => if i=j then u else x j

def hitOn : Ax → W → W → Nat
  | [], _, _ => 1
  | i::J, b, x => if b i = x i then 0 else hitOn J b x

def freq (I : Ax) (L : Fam) (x : W) := total L (fun b => hitOn I b x)
def Valid (I : Ax) (L : Fam) : Prop := ∀ x, freq I L x = 0 ∨ freq I L x = 2

def part (L : Fam) (i : Nat) (v : Fin 3) := L.filter fun b => b i == v
def cut (L : Fam) (i : Nat) (v : Fin 3) := L.filter fun b => !(b i == v)
def size (L : Fam) (i : Nat) (v : Fin 3) := (part L i v).length

def censusOn : Ax → (W → Nat) → W → Nat
  | [], f, x => f x
  | i::J, f, x => sum3 (fun u => censusOn J f (put x i u))

def weight (I : Ax) (f : W → Nat) := censusOn I f (fun _ => 0)

def single (I : Ax) (L : Fam) := weight I (fun x => if freq I L x = 1 then 1 else 0)
def line (I : Ax) (L : Fam) (i : Nat) := single (I.erase i) (part L i 0)
def full (I : Ax) (L : Fam) := total I (line I L)

variable {I J : Ax} {L : Fam} {i j : Nat}

theorem hit_perm (e : I.Perm J) (b x : W) : hitOn I b x = hitOn J b x := by
  induction e with
  | nil => rfl
  | cons i _ ih => simp only [hitOn,ih]
  | swap a b l => simp only [hitOn]; split <;> split <;> rfl
  | trans _ _ h k => exact h.trans k

theorem freq_perm (e : I.Perm J) (L : Fam) (x : W) : freq I L x = freq J L x := by
  simp only [freq,hit_perm e]

theorem Valid.permute (h : Valid I L) (e : I.Perm J) : Valid J L := by
  intro x; rw [←freq_perm e]; exact h x

theorem bring (hi : i ∈ I) : I.Perm (i :: I.erase i) := List.perm_cons_erase hi

private theorem put_comm (x : W) (a b : Nat) (u v : Fin 3) (h : a ≠ b) :
    put (put x a u) b v = put (put x b v) a u := by
  funext j; unfold put; split <;> split <;> grind

theorem census_perm (e : I.Perm J) (f : W → Nat) (x : W) :
    censusOn I f x = censusOn J f x := by
  induction e generalizing x with
  | nil => rfl
  | cons i _ ih => simp only [censusOn,ih]
  | swap a b l =>
    by_cases h : a=b
    · subst a; rfl
    simp only [censusOn,sum3,put_comm _ _ _ _ _ h]
    omega
  | trans _ _ h k => exact (h _).trans (k _)

theorem single_perm (e : I.Perm J) (L : Fam) : single I L = single J L := by
  simp only [single,weight,freq_perm e,census_perm e]

theorem hit_put {x b : W} (hn : i ∉ I) (v : Fin 3) :
    hitOn I b (put x i v) = hitOn I b x := by
  induction I with
  | nil => rfl
  | cons k I ih =>
    simp only [List.mem_cons,not_or] at hn
    have : put x i v k = x k := ite_eq_right hn.1
    simp only [hitOn,this,ih hn.2]

theorem slice_freq (hn : i ∉ I) (L : Fam) (x : W) (v : Fin 3) :
    freq (i::I) L (put x i v) = freq I (cut L i v) x := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    unfold freq cut at ih ⊢
    rw [total_cons,ih]
    by_cases e : b i = v <;>
      simp only [List.filter_cons,hitOn,show put x i v i = v from ite_eq_left rfl,
        hit_put hn] <;> simp [e]

theorem Valid.slice (h : Valid I L) (hd : I.Nodup) (hi : i ∈ I) (v : Fin 3) :
    Valid (I.erase i) (cut L i v) := by
  intro x
  rw [← slice_freq (hd.not_mem_erase)]
  exact h.permute (bring hi) _

theorem split3 (f : W → Nat) (L : Fam) (i : Nat) :
    total L f = sum3 (fun v => total (part L i v) f) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [sum3,part] at ih ⊢
    rcases (show b i=0 ∨ b i=1 ∨ b i=2 by omega) with h|h|h <;>
      simp [h] <;> omega

theorem len3 (L : Fam) (i : Nat) : sum3 (size L i) = L.length := by
  have := split3 (fun _ => 1) L i
  simp only [sum3,total_const,Nat.one_mul] at this
  exact this.symm

theorem split (f : W → Nat) (L : Fam) (i : Nat) (v : Fin 3) :
    total (part L i v) f + total (cut L i v) f = total L f := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    unfold cut part at ih ⊢
    by_cases e : b i = v <;> simp [e] <;> omega

theorem len_cut (L : Fam) (i : Nat) (v : Fin 3) :
    size L i v + (cut L i v).length = L.length := by
  simpa only [size,total_const,Nat.one_mul] using split (fun _ => 1) L i v

theorem part_cut (L : Fam) (i j : Nat) (v w : Fin 3) :
    part (cut L i v) j w = cut (part L j w) i v := by
  simp only [part,cut,List.filter_filter,Bool.and_comm]

theorem total_perm {α : Type} {A B : List α} (e : A.Perm B) (f : α → Nat) : total A f = total B f := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [total_cons,ih]
  | swap => simp only [total_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem census_put (I : Ax) (f : W → Nat) (x : W) (hn : i ∉ I) (v : Fin 3) :
    censusOn I f (put x i v) = censusOn I (fun y => f (put y i v)) x := by
  induction I generalizing x with
  | nil => rfl
  | cons j I ih =>
    simp only [List.mem_cons,not_or] at hn
    simp only [censusOn,put_comm _ _ _ _ _ hn.1,ih _ hn.2]

theorem line_slice (L : Fam) (hd : I.Nodup) (hi : i ∈ I) (_hj : j ∈ I) (hne : i ≠ j) :
    line I L j = sum3 (fun v => line (I.erase i) (cut L i v) j) := by
  have hm : i ∈ I.erase j := (List.mem_erase_of_ne hne).mpr hi
  have hp : (I.erase j).erase i = (I.erase i).erase j := List.erase_comm ..
  have hn : i ∉ (I.erase j).erase i := (hd.erase _).not_mem_erase
  rw [line,single_perm (bring hm)]
  simp only [line,part_cut,single,weight,censusOn,census_put _ _ _ hn,slice_freq hn]
  rw [hp]

theorem full_slice (L : Fam) (hd : I.Nodup) (hi : i ∈ I) :
    full I L = line I L i + sum3 (fun v => full (I.erase i) (cut L i v)) := by
  have eq : total (I.erase i) (line I L) =
      total (I.erase i) (fun j => sum3 (fun v => line (I.erase i) (cut L i v) j)) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    exact line_slice L hd hi (List.mem_of_mem_erase hj)
      (by intro e; subst j; exact hd.not_mem_erase hj)
  unfold full
  rw [total_perm (bring hi)]
  change line I L i + total (I.erase i) (line I L) = _
  rw [eq]
  simp only [sum3,total_plus]

theorem size_cap (h : Valid I L) (hd : I.Nodup) (hi : i ∈ I) (x : W) :
    let g := fun v => freq (I.erase i) (part L i v) x
    (g 0 = 1 ∧ g 1 = 1 ∧ g 2 = 1) ∨
    (g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0) ∨
    (g 0 = 2 ∧ g 1 = 0 ∧ g 2 = 0) ∨
    (g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 0) ∨
    (g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 2) := by
  have e (v : Fin 3) := h.slice hd hi v x
  have := e 0; have := e 1; have := e 2
  have a (v) := split (fun b => hitOn (I.erase i) b x) L i v
  have := a 0; have := a 1; have := a 2
  have := split3 (fun b => hitOn (I.erase i) b x) L i
  simp only [freq,sum3] at *
  omega

theorem line_value (h : Valid I L) (hd : I.Nodup) (hi : i ∈ I) (v : Fin 3) :
    single (I.erase i) (part L i v) = line I L i := by
  unfold line single
  apply congrArg (weight (I.erase i)); funext x
  have := size_cap h hd hi x
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> grind

end Ternary.FiberPair
