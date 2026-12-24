import Ternary.MyrtleLedger

/-! At equality all positive triples are blocks of a Steiner triple system, with multiplicity six. -/
namespace Ternary.Myrtle
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

variable {f : Plan d}

theorem exactT {F G : Array3 d} (p : ∀ i j k, F i j k ≤ G i j k) (q : sumT F = sumT G)
    (i j k : Fin d) : F i j k = G i j k := by
  let r := fun i j k => G i j k - F i j k
  have e : (fun i j k => r i j k + F i j k) = G := by
    funext i j k; exact Nat.sub_add_cancel (p i j k)
  have a := addT r F
  rw [e] at a
  have b : r i j k ≤ sumT r :=
    Nat.le_trans (sumI_ge (r i j) k)
      (Nat.le_trans (sumI_ge (fun j => sumI (r i j)) j)
        (sumI_ge (fun i => sumI (fun j => sumI (r i j))) i))
  have := p i j k
  unfold r at b
  unfold r at a
  omega

theorem Route.equality (R : Route L f) (H : Base L) (e : demand L = 3*C L 3)
    (i j k : Fin d) : Six (bids L f) i j k = 3*size3 L i j k := by
  apply exactT (F := Six (bids L f)) (G := fun i j k => 3*size3 L i j k)
  · intro a b c; exact Nat.le_trans (Nat.le_add_right _ _) (R.price H a b c).1
  rw [six_total,mulT,size_total,(H.aggregate f).1,e]; omega

theorem Route.optimal (R : Route L f) (H : Base L) (e : demand L = 3*C L 3)
    (p : size3 L i j k ≠ 0) :
    Distinct i j k ∧ Xi L i = 0 ∧ size3 L i j k = 6 ∧ bids L f i j k = 3 ∧
      ∀ v, tip L i j k v = 4 := by
  have h : Distinct i j k := by
    unfold size3 at p; unfold Distinct; split at p <;> first | assumption | contradiction
  have y : size3 L i j k = Sora.count L i j k := ite_eq_left h
  have z := R.equality H e i j k
  rw [three_fees,y] at z
  have a := (R.ceiling H i j k).1
  have b := (R.ceiling H j i k).1
  have c := (R.ceiling H k i j).1
  rw [← c12 L i j k] at b
  rw [c12 L k i j,c23 L i k j] at c
  obtain ⟨x,t,r⟩ := (R.two_cuts H (i:=i) (j:=j) (k:=k)
    (by omega) (by rw [c12 L j i k]; omega)).resolve_left (by omega)
  refine ⟨h,?_,by omega,t,fun v => (r v).1⟩
  by_cases b : Xi L i = 0
  · exact b
  rw [dead f b] at t
  contradiction

/-- Counts on the actual supports, not just on abstract incidences. -/
def Design (L : List (Box d)) : Prop :=
  (∀ i j k, size3 L i j k ≠ 0 → Xi L i = 0 ∧ size3 L i j k = 6 ∧
     ∀ v, tip L i j k v = 4) ∧
  (∀ i j, Xi L i = 0 → Xi L j = 0 → i ≠ j →
     ∃ k, Distinct i j k ∧ Xi L k = 0 ∧ ∀ l, size3 L i j l = if l=k then 6 else 0)

theorem Base.design (H : Base L) (e : demand L = 3*C L 3) : Design L := by
  obtain ⟨f,R⟩ := H.choose
  constructor
  · intro i j k p
    obtain ⟨_,a,b,_,c⟩ := R.optimal H e p
    exact ⟨a,b,c⟩
  intro i j a b ij
  have q := H.bill f a j
  simp only [b,Ne.symm ij,ite_false] at q
  have s : sumI (bids L f i j) = 3 := by omega
  obtain ⟨k,hk⟩ := find_odd (bids L f i j) (by rw [s])
  have p : size3 L i j k ≠ 0 := by
    have t := R.equality H e i j k
    unfold Six at t; omega
  obtain ⟨h,_,x,y,_⟩ := R.optimal H e p
  have u : size3 L k i j ≠ 0 := by rw [size12,size23 L i k j]; exact p
  refine ⟨k,h,(R.optimal H e u).2.1,?_⟩
  intro l
  by_cases lk : l=k
  · subst l; simp [x]
  simp only [lk,ite_false]
  by_cases r : size3 L i j l = 0
  · exact r
  have v := (R.optimal H e r).2.2.2.1
  have := sum_two_le (bids L f i j) lk
  omega

theorem Design.six (H : Design L) : C L 3 % 6 = 0 := by
  let g : Array3 d := fun i j k => size3 L i j k / 6
  have a : sumT g = 6*sumT (once g) := by
    apply sym_counts
    · intro i j k; unfold g; rw [size12 L i j k]
    · intro i j k; unfold g; rw [size23 L i j k]
    · intro i j k e; unfold g size3; unfold Distinct at e; simp [e]
  have b : (fun i j k => 6*g i j k) = size3 L := by
    funext i j k; unfold g
    by_cases q : size3 L i j k = 0
    · rw [q]
    rw [(H.1 i j k q).2.1]
  have r := mulT 6 g
  rw [b,a,size_total] at r; omega

end Ternary.Myrtle
