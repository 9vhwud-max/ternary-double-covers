import Ternary.KiteDichotomy

namespace Ternary.Kite
open Lower Chart DawnMix CometCore CometInd HaloAxis KiteCore
open scoped Classical
set_option maxHeartbeats 2400000
variable {d : Nat} {A M : List (Box (d+1))}

private theorem fullLetter (h : Mixed A M) (s : A.length=7)
    (i : Fin (d+1)) (v : Fin 3) (many : 6 ≤ total A (tag i v)) :
    ∀ b ∈ A, axis b i = .one v := by
  have outside (x : Point (d+1)) (z : axis x i ≠ v) : tally A x = 0 := by
    have u : tally A x + total A (tag i v) ≤ total A (fun _ => 1) := by
      change total A (fun b => hit b x) + _ ≤ _
      rw [←total_plus]
      apply total_le;intro b _
      unfold tag
      split
      · next w => rw [selectAt b x i,w];simp [Side.hit,z]
      · have := hitBit b x;omega
    rw [total_const,Nat.one_mul] at u
    have := EmberLift.twice h x;omega
  intro b m
  have w (t) (p : (axis b i).hit t=1) : t=v := by
    apply Classical.byContradiction;intro no
    obtain ⟨y,a⟩ := JadeDist.inside (shrink b i)
    have u : hit b (extendAt y i t) ≤ tally A (extendAt y i t) :=
      member (fun c => hit c (extendAt y i t)) m
    have j {n : Nat} (y : Point n) (i : Fin (n+1)) (t : Fin 3) :
        axis (extendAt y i t) i = t := by
      induction n with
      | zero => rw [show i=0 by omega];rfl
      | succ n ih =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact ih y.2 i
    rw [outside _ (by rw [j];exact no),inserted,p,a] at u;omega
  have k (r : Side) (v : Fin 3) (f : ∀ t, r.hit t=1 → t=v) : r=.one v := by
    cases r with | one u | omitOne u => revert u v;decide
  exact k _ _ w

theorem uniformAxis (lo : KiteCore.Local A M) (h : Mixed A M)
    (bad : A.length+M.length < 2^(d+1)) (s : A.length=7) (i : Fin (d+1)) :
    (∀ b ∈ A, ∃ v, axis b i = .omitOne v) ∨
    (∃ v, ∀ b ∈ A, axis b i = .one v) := by
  rcases coarse h lo bad s i with a|a
  · left;intro b m
    have y := member (flag i) m
    cases e : axis b i with
    | omitOne v => exact ⟨v,rfl⟩
    | one v =>
      have j (t : Fin 3) : 2-size (.one t)=1 := by revert t;decide
      unfold flag at y a;rw [e,j] at y;omega
  right
  have ex : ∃ b ∈ A, flag i b ≠ 0 := by
    apply Classical.byContradiction;intro no
    have := total_le A (flag i) (fun _ => 0) (fun b m =>
      Nat.le_of_not_gt (fun k => no ⟨b,m,Nat.ne_of_gt k⟩))
    rw [total_const] at this;omega
  obtain ⟨b,m,y⟩ := ex
  obtain ⟨v,u⟩ : ∃ v, axis b i=.one v := by
    cases e : axis b i with
    | one v => exact ⟨v,rfl⟩
    | omitOne v =>
      have j (t : Fin 3) : 2-size (.omitOne t)=0 := by revert t;decide
      unfold flag at y;rw [e,j] at y;contradiction
  refine ⟨v,fullLetter h s i v ?_⟩
  have l := member (tag i v) m
  rw [show tag i v b=1 by simp [tag,u]] at l
  have z := crossPrice A i v
  have k := EmberLift.edgeDemand (k:=1) h (by omega)
  dsimp only at z
  rw [s] at z
  apply Classical.byContradiction;intro no
  have c := Nat.mul_le_mul_left (2*total A (tag i v))
    (show 6-total A (tag i v) ≤ total A (flag i)-total A (tag i v) by omega)
  rcases (show total A (tag i v)=1 ∨ total A (tag i v)=2 ∨ total A (tag i v)=3 ∨
    total A (tag i v)=4 ∨ total A (tag i v)=5 by omega) with w|w|w|w|w <;>
      rw [w] at c z <;> omega

theorem commonPair {n : Nat} {b c : Box n}
    (p : ∀ i, ∃ v w, axis b i = .omitOne v ∧ axis c i = .omitOne w) :
    live b c := by
  induction n with
  | zero => exact ⟨(),by change (1:Nat)*1 ≠ 0;decide⟩
  | succ n ih =>
    have k (s t : Side) (v w : Fin 3) (a : s=.omitOne v) (e : t=.omitOne w) :
        ∃ j, s.hit j=1 ∧ t.hit j=1 := by
      subst s;subst t;revert v w;decide
    obtain ⟨v,w,u,l⟩ := p 0
    obtain ⟨j,x,y⟩ := k b.1 c.1 v w u l
    obtain ⟨z,h⟩ := ih (b:=b.2) (c:=c.2) (fun i => p i.succ)
    refine ⟨(j,z),?_⟩
    unfold inter at *
    simp only [hit,x,y,Nat.one_mul];exact h

theorem same {n : Nat} {b c : Box n} (p : ∀ i, axis b i=axis c i) : b=c := by
  induction n with
  | zero => cases b;cases c;rfl
  | succ n ih => exact Prod.ext (p 0) (ih (fun i => p i.succ))

theorem denseSeven (lo : KiteCore.Local A M) (h : Mixed A M)
    (bad : A.length+M.length < 2^(d+1)) (s : A.length=7) :
    20 ≤ CometInd.edges A := by
  by_cases e : ∃ i, ¬Changes A i
  · obtain ⟨i,y⟩ := e
    exact (twenty h y lo bad s).1
  have f (i) : ∀ b ∈ A, ∃ v, axis b i = .omitOne v := by
    rcases uniformAxis lo h bad s i with q|⟨v,q⟩
    · exact q
    exact False.elim (e ⟨i,fun ⟨_,b,m,c,n,_,_,z⟩ => z ((q b m).trans (q c n).symm)⟩)
  have a : total A (fun b => total A (miss b)) ≤ total A (fun _ => 0) := by
    apply total_le;intro b m
    rw [show 0=total A (fun _ => 0) by simp [total_const]]
    apply total_le;intro c n
    have k : live b c := commonPair (fun i =>
      ⟨(f i b m).choose,(f i c n).choose,(f i b m).choose_spec,(f i c n).choose_spec⟩)
    simp [miss,k]
  rw [total_const] at a
  have z := missing A;rw [s] at z;omega

end Ternary.Kite
