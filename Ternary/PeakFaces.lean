import Ternary.PeakMate

/-! Minimum mask partitions on two faces leave no room for
a shortfall from a third face priced at the floor. -/
namespace Ternary.Peak
open Lower Chart DawnMix HaloAxis KiteCore
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+1))} {i : Fin (d+1)}

private theorem sub (M : List (Box (d+1))) (i : Fin (d+1)) {v : Fin 3} {s : Side}
    (e : s.hit v=1) (f : Box d → Nat) :
    total (bucket M i s) f ≤ total (restrictList M i v) f := by
  rw [bucketSum,restrict_total]
  apply total_le; intro b _
  split
  · next k => simp [k,e]
  exact Nat.zero_le _

theorem disjoint (h : Mixed A M) (i : Fin (d+1)) {s t : Side} (ne : s ≠ t)
    {j : Fin 3} (a : s.hit j=1) (b : t.hit j=1)
    {x y : Box d} (m : x ∈ bucket M i s) (n : y ∈ bucket M i t) :
    mate x y = 0 := by
  apply Classical.byContradiction;intro nz
  obtain ⟨p,u,v⟩ := meet nz
  let f := fun c => hit c p
  have e := CometInd.member f m
  have r := CometInd.member f n
  have q : total (bucket M i s) f + total (bucket M i t) f ≤
      total (restrictList M i j) f := by
    rw [bucketSum,bucketSum,restrict_total,←total_plus]
    apply total_le;intro z _
    by_cases k : axis z i=s
    · simp [k,ne,a]
    by_cases l : axis z i=t
    · simp [l,Ne.symm ne,b]
    simp [k,l]
  have z := sliceMixed h i j p
  change _+2*total (restrictList M i j) f=2 at z
  change hit x p ≤ _ at e
  change hit y p ≤ _ at r
  omega

private theorem onlyOne (h : Mixed A M) (i : Fin (d+1)) (v : Fin 3)
    {x : Box d} (m : x ∈ bucket M i (.omitOne v)) :
    total (restrictList M i v) (mate x) ≤ total (bucket M i (.one v)) (mate x) := by
  rw [restrict_total,bucketSum]
  apply total_le;intro b n
  cases e : axis b i with
  | one j =>
    by_cases w : v=j
    · simp [w,Side.hit]
    simp [Side.hit,w,Ne.symm w]
  | omitOne j =>
    by_cases w : v=j
    · simp [w,Side.hit]
    obtain ⟨k,a,r⟩ : ∃ k, (Side.omitOne v).hit k=1 ∧ (Side.omitOne j).hit k=1 :=
      (by decide : ∀ l m, ∃ k, (Side.omitOne l).hit k=1 ∧ (Side.omitOne m).hit k=1) v j
    have o : shrink b i ∈ bucket M i (.omitOne j) :=
      List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨n,by simp [e]⟩,rfl⟩
    rw [disjoint h i (by simp [w] : Side.omitOne v ≠ Side.omitOne j) a r m o]
    simp

def Perfect (M : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) : Prop :=
  (∀ x, tally (restrictList M i v) x=1) ∧ (restrictList M i v).length=2^d

theorem facePrice (h : Mixed A M) {v w : Fin 3} (ne : v ≠ w)
    (p : Perfect M i v) (q : Perfect M i w) :
    (bucket M i (.omitOne v)).length ≤ (bucket M i (.one v)).length := by
  let L := bucket M i (.omitOne v)
  let R := bucket M i (.one v)
  have a : total L (fun _ => 1) ≤ total L (fun x => total R (mate x)) := by
    apply total_le;intro x m
    exact Nat.le_trans (Nat.le_of_eq (matching p.1 p.2 x).symm) (onlyOne h i v m)
  have b : total R (fun y => total L (mate y)) ≤ total R (fun _ => 1) := by
    apply total_le;intro y _
    exact Nat.le_trans (sub M i (v:=w) (s:=.omitOne v) (by simp [Side.hit,Ne.symm ne]) (mate y))
      (Nat.le_of_eq (matching q.1 q.2 y))
  have swap (U V : List (Box d)) :
      total U (fun x => total V (mate x)) = total V (fun y => total U (mate y)) := by
    induction U with
    | nil => simp [total_const]
    | cons c U ih =>
      simp only [total_cons,total_plus,ih]
      rw [show (fun y => mate y c) = mate c by funext y;exact symm _ _]
  rw [swap] at a
  rw [total_const,Nat.one_mul] at a b
  exact Nat.le_trans a b

private theorem divideMask (M : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    total M (flag i) + (restrictList M i v).length + (bucket M i (.omitOne v)).length =
      M.length + (bucket M i (.one v)).length := by
  have e (s : Side) : (2-size s)+s.hit v+(if s=.omitOne v then 1 else 0) =
      1+(if s=.one v then 1 else 0) := by
    cases s with | one j | omitOne j => revert v j;decide
  have l (U : List (Box d)) : U.length = total U (fun _ => 1) := by simp [total_const]
  rw [l,l,l,restrict_total,bucketSum,bucketSum,
    show M.length=total M (fun _=>1) by simp [total_const]]
  simp only [Nat.mul_one,←total_plus,flag,e]

/-- This obstruction allows arbitrarily many ordinary occurrences. -/
theorem twoFaces (h : Mixed A M) {v w : Fin 3} (ne : v ≠ w)
    (p : Perfect M i v) (q : Perfect M i w) : M.length ≤ total M (flag i)+2^d := by
  have := facePrice h ne p q
  have := divideMask M i v
  have := p.2
  omega

private theorem atOther (h : Mixed A M) {v : Fin 3}
    (t : ∀ b ∈ A, axis b i=.one v)
    (eq : ∀ j, (restrictList A i j).length+(restrictList M i j).length=2^d)
    {j : Fin 3} (ne : j ≠ v) : Perfect M i j := by
  have a : restrictList A i j=[] := by
    unfold restrictList
    rw [List.filter_eq_nil_iff.mpr (by intro b m;simp [t b m,Side.hit,ne])]
    rfl
  have p := sliceMixed h i j
  specialize eq j
  rw [a] at p eq
  refine ⟨fun x => ?_,by simpa using eq⟩
  have e := p x
  rw [show tally [] x=0 by rfl] at e
  omega

theorem alignedFloor (h : Mixed A M) {v : Fin 3}
    (t : ∀ b ∈ A, axis b i=.one v)
    (eq : ∀ j, (restrictList A i j).length+(restrictList M i j).length=2^d) :
    2^(d+1) ≤ A.length+M.length := by
  obtain ⟨j,k,r,u,a⟩ : ∃ j k : Fin 3, j≠v ∧ k≠v ∧ j≠k :=
    (by decide : ∀ x, ∃ j k : Fin 3, j≠x ∧ k≠x ∧ j≠k) v
  have z := twoFaces h a (atOther h t eq r) (atOther h t eq u)
  have l := NovaCover.lengths A i
  have m := NovaCover.lengths M i
  have f : total A (flag i) = A.length := by
    have s (b) (m : b ∈ A) : flag i b=1 := by
      rw [flag,t b m,(by decide : ∀ w, size (.one w)=1) v]
    have r := total_le A (flag i) (fun _=>1) (fun b m => Nat.le_of_eq (s b m))
    have q := total_le A (fun _=>1) (flag i) (fun b m => Nat.le_of_eq (s b m).symm)
    simpa [total_const] using Nat.le_antisymm r q
  rw [LimeProfile.singles,sum3] at l m
  have := eq 0;have := eq 1;have := eq 2
  rw [Nat.pow_succ]
  omega

end Ternary.Peak
