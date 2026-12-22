import Ternary.JadeDiagTrim
import Ternary.LabelDefs
import Ternary.JadeSliceRules

/-! Simultaneous diagonal deletion, trimming and any further certified
replacement, followed by the six-map joint test. -/
namespace Ternary.JadeDiag
open Lower Chart DawnMix Label JadeSlice
open scoped Classical
set_option maxHeartbeats 2700000
variable {d : Nat} {A M : List (Box (d+2))} {R : List (Box d)}

private theorem partition {L : List (Box (d+2))}
    (n : R.Nodup) (p : ∀ b ∈ L, rest b ∈ R) (f : I → I) :
    total R (fun t => keptAt L t f) = kept L f := by
  have pivot (t : Box d) (x : Nat) (K : List (Box d)) (no : K.Nodup) :
      total K (fun z => if t=z then x else 0) = if t ∈ K then x else 0 := by
    induction K with
    | nil => simp
    | cons b K ih =>
      obtain ⟨w,nn⟩ := List.nodup_cons.mp no
      by_cases a : t=b
      · subst b;simp only [total_cons,ih nn];simp [w]
      simp [a,ih nn]
  induction L with
  | nil => simp [keptAt,kept,total_const]
  | cons b L ih =>
    have y := ih (fun z hz => p _ (List.mem_cons_of_mem b hz))
    simp only [keptAt,kept,total_cons,total_plus] at y ⊢
    rw [pivot _ _ _ n,ite_eq_left (p _ List.mem_cons_self),y]

noncomputable def trim (A M : List (Box (d+2))) (R : List (Box d)) (f : I → I) :=
  kept (A++M) f - price A M R (graph f)

theorem trimExact (h : Mixed A M) (p : Represents A M R) (f : I → I) :
    price A M R (graph f) + trim A M R f + deleted (A++M) f =
    A.length + M.length := by
  have q : price A M R (graph f) ≤ kept A f + kept M f := by
    rw [←partition (L:=A) p.1 (fun b hb => p.2 b (List.mem_append_left _ hb)) f,
        ←partition (L:=M) p.1 (fun b hb => p.2 b (List.mem_append_right _ hb)) f,
        ←total_plus]
    exact total_le _ _ _ (packet h p f)
  have t : kept (A++M) f = kept A f + kept M f := by simp [kept,total]
  have := accounting (A++M) f
  rw [List.length_append] at this
  unfold trim;omega

theorem combined (lo : Floor (d+1)) (h : Mixed A M) (p : Represents A M R) (f : I → I)
    {r : Nat}
    (sv : Saves (pack R id (profile A M (graph f)) 1) (pack R id (profile A M (graph f)) 2) r) :
    2^(d+1) + deleted (A++M) f + trim A M R f + r ≤ A.length + M.length := by
  obtain ⟨k,e⟩ := compressed h p (graph f)
  have := sv.fee k lo
  have := trimExact h p f;omega

theorem graphBound (lo : Floor (d+1)) (h : Mixed A M) (p : Represents A M R) (f : I → I) :
    2^(d+1) + deleted (A++M) f + trim A M R f ≤ A.length + M.length := by
  have := anyThree lo h p (graph f)
  have := trimExact h p f;omega

theorem oneShort (lo : Floor (d+1)) (h : Mixed A M) (p : Represents A M R)
    (short : A.length + M.length + 1 = 2^(d+2)) (f : I → I) :
    deleted (A++M) f + trim A M R f < 2^(d+1) := by
  have := graphBound lo h p f
  rw [Nat.pow_succ] at short;omega

def singles (L : List (Box (d+2))) :=
  total L (fun b => (2-size b.1) + (2-size b.2.1))

theorem permutationCount (L : List (Box (d+2))) :
    total perms (fun s => deleted L (act s)) = 2 * singles L := by
  have t (u v : Side) : total perms (fun s =>
        1-active (tri (fun i => u.hit i * v.hit (act s i)))) =
        2*((2-size u)+(2-size v)) := by
    cases u with
    | one i | omitOne i =>
      cases v with
      | one j | omitOne j => revert i j;decide
  induction L with
  | nil => simp [singles,deleted,total_const]
  | cons b L ih =>
    have e (s : S3) : deleted (b::L) (act s) =
        1-active (tri (fun i => b.1.hit i * b.2.1.hit (act s i))) + deleted L (act s) := rfl
    rw [funext e,total_plus,t,ih]
    simp only [singles,total_cons,Nat.mul_add]

theorem simultaneous (lo : Floor (d+1)) (h : Mixed A M) (p : Represents A M R)
    {g : Nat} (gap : A.length + M.length + g = 2^(d+2)) :
    2 * singles (A++M) + total perms (fun s => trim A M R (act s)) + 6*g ≤ 6*2^(d+1) := by
  have t := total_le perms _ _ (fun s _ => graphBound lo h p (act s))
  rw [total_plus,total_plus,total_const,total_const,permutationCount,show perms.length=6 by rfl] at t
  rw [Nat.pow_succ] at gap
  omega

end Ternary.JadeDiag
