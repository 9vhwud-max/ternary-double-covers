import Ternary.JadeDiagCode
import Ternary.DawnFindTail

/-! Compress all indistinguishable tails, without any assumption of
distinct boxes or disjointness of ordinary boxes. -/
namespace Ternary.JadeDiag
open Lower Chart DawnMix
open scoped Classical
set_option maxHeartbeats 2700000
variable {d : Nat} {A M : List (Box (d+2))}
abbrev Cell := I × I

def rest (b : Box (d+2)) : Box d := b.2.2
def covers (b : Box (d+2)) (v : Cell) := b.1.hit v.1 * b.2.1.hit v.2

def Represents (A M : List (Box (d+2))) (R : List (Box d)) :=
  R.Nodup ∧ ∀ b ∈ A++M, rest b ∈ R

theorem support (A M : List (Box (d+2))) :
    ∃ R : List (Box d), Represents A M R ∧ ∀ t ∈ R, ∃ b ∈ A++M, rest b = t := by
  have dedup (L : List (Box d)) :
      ∃ R : List (Box d), R.Nodup ∧ ∀ t, t ∈ R ↔ t ∈ L := by
    induction L with
    | nil => exact ⟨[],by simp⟩
    | cons b L ih =>
      obtain ⟨R,n,h⟩ := ih
      by_cases m : b ∈ R
      · refine ⟨R,n,fun t => ?_⟩
        simp only [List.mem_cons,←h]
        grind
      refine ⟨b::R,List.nodup_cons.mpr ⟨m,n⟩,?_⟩
      simp [h]
  obtain ⟨R,n,h⟩ := dedup ((A++M).map rest)
  simp only [List.mem_map] at h
  exact ⟨R,⟨n,fun b hb => (h _).mpr ⟨b,hb,rfl⟩⟩,fun t ht => (h _).mp ht⟩

noncomputable def cell (L : List (Box (d+2))) (t : Box d) (v : Cell) :=
  total L (fun b => if rest b = t then covers b v else 0)

noncomputable def amount (A M : List (Box (d+2))) (t : Box d) (v : Cell) :=
  cell A t v + 2*cell M t v

private theorem pivot (t : Box d) (f : Box d → Nat) (L : List (Box d)) (n : L.Nodup) :
    total L (fun z => if t = z then f z else 0) = if t ∈ L then f t else 0 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    obtain ⟨no,nn⟩ := List.nodup_cons.mp n
    by_cases a : t=b
    · subst b;simp only [total_cons,ih nn];simp [no]
    simp [a,ih nn]

private theorem weighted {L : List (Box (d+2))} {R : List (Box d)}
    (n : R.Nodup) (p : ∀ b ∈ L, rest b ∈ R) (v : Cell) (x : Point d) :
    total R (fun t => cell L t v * hit t x) = tally L (v.1,v.2,x) := by
  induction L with
  | nil => simp [cell,tally,total_const]
  | cons b L ih =>
    have k (t : Box d) : cell (b::L) t v * hit t x =
        (if rest b = t then covers b v * hit t x else 0) + cell L t v * hit t x := by
      unfold cell;rw [total_cons,Nat.add_mul];split <;> simp
    rw [funext k,total_plus,pivot (rest b) (fun t => covers b v * hit t x) R n,
      ite_eq_left (p b List.mem_cons_self),ih (fun z hz => p _ (List.mem_cons_of_mem b hz))]
    have e : hit b (v.1,v.2,x) = covers b v * hit (rest b) x := by
      unfold covers rest;exact (Nat.mul_assoc _ _ _).symm
    rw [←e];rfl

variable {R : List (Box d)}

theorem exactTotal (h : Mixed A M) (p : Represents A M R) (v : Cell) (x : Point d) :
    total R (fun t => amount A M t v * hit t x) = 2 := by
  have a := weighted (L:=A) p.1 (fun b hb => p.2 b (List.mem_append_left _ hb)) v x
  have m := weighted (L:=M) p.1 (fun b hb => p.2 b (List.mem_append_right _ hb)) v x
  unfold amount
  simp only [Nat.add_mul,Nat.mul_assoc 2,total_plus,total_scale,a,m]
  exact h (v.1,v.2,x)

private theorem bounded (L : List (Box d)) (f : Box d → Nat) (t : Box d) (m : t ∈ L) :
    f t ≤ total L f := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    rw [total_cons]
    rcases List.mem_cons.mp m with rfl|u
    · omega
    have := ih u;omega

theorem small (h : Mixed A M) (p : Represents A M R) (t : Box d) (m : t ∈ R) (v : Cell) :
    amount A M t v ≤ 2 := by
  obtain ⟨x,e⟩ := DawnFind.attained t
  have a := bounded R (fun b => amount A M b v * hit b x) t m
  rw [e,Nat.mul_one,exactTotal h p] at a
  exact a

end Ternary.JadeDiag
