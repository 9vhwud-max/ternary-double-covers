import Ternary.Nova

/-! Parity after grouping projected marks by their omitted or singleton letter. -/
namespace Ternary.Opal
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteCore CometInd CometCore SupportCode
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 4000000
variable {d : Nat}

def oddMass (B : List (Box d)) : Nat := census 1 1 (fun x => count B x % 2)

theorem cap (B : List (Box d)) : oddMass B ≤ 2^d*B.length := by
  rw [←census_count]
  exact census_mono 1 1 (fun _ => Nat.mod_le _ _)

theorem one {B : List (Box d)} (s : B.length=1) : oddMass B = 2^d := by
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp s
  have e : oddMass [b] = census 1 1 (count [b]) := by
    apply congrArg (census 1 1);funext x
    simp [count,oddHit]
  rw [e,census_count];simp

private theorem entry (f : Window d → Nat) (x : Window d) :
    f x ≤ census 1 1 f := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨u,x⟩ := x
    rw [census]
    apply Nat.le_trans _ (ih _ x)
    simp only [Nat.one_mul]
    cases u with
    | none => omega
    | some j =>
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega

theorem refund (B : List (Box d)) (x : Window d) :
    oddMass B + 2*(count B x / 2) ≤ 2^d*B.length := by
  have c := entry (fun y => 2*(count B y / 2)) x
  have e := census_mono 1 1 (f:=fun y => (count B y % 2)+2*(count B y/2))
    (g:=count B) (fun _ => by omega)
  rw [census_add,census_count] at e
  unfold oddMass;omega

def classes (A : List (Box (d+1))) (i : Fin (d+1)) (c : Fin 3 → Side) :=
  sum3 (fun v => oddMass (bucket A i (c v)))

private theorem side (s v x : Nat) (u : (s+x)%2=v%2) :
    (s%2=0 → x%2=v%2) ∧ (s%2≠0 → x%2+v%2=1) := by
  rw [Nat.add_mod] at u
  omega

private theorem change (s m : Nat) (h : m%2=0) :
    (s%2=0 → ((m+2*s)/2)%2=(m/2)%2) ∧
    (s%2≠0 → ((m+2*s)/2)%2+(m/2)%2=1) := by
  have t : (m+2*s)/2=m/2+s := by omega
  rw [t,Nat.add_mod]
  omega

private theorem pay (p q g f : Nat) (s : 1 ≤ p) (u : p+q=3) (e : f+g=1)
    (n : Nat) (a : n=0 → q=0) :
    3*f+q+g ≤ p+4*(if n=0 then g else 1) ∧
    6*f+q ≤ 2*p+6*(if n=0 then g else 1) := by
  split <;> omega

private theorem numeric (a b c x y z m n : Nat)
    (m1 : m%2=0)
    (u : (a+b+c+x)%2=a%2) (v : (a+b+c+y)%2=b%2) (w : (a+b+c+z)%2=c%2)
    (e : n=0 → x=0 ∧ y=0 ∧ z=0) :
    let F := ((m+2*(a+b+c))/2)%2
    let g := (m/2)%2
    let r := if n=0 then g else 1
    let P := a%2+b%2+c%2
    let S := x%2+y%2+z%2
    3*F+S+g ≤ P+4*r ∧ 6*F+S ≤ 2*P+6*r := by
  dsimp only
  by_cases h : (a+b+c)%2=0
  · rw [(side _ _ _ u).1 h,(side _ _ _ v).1 h,(side _ _ _ w).1 h,(change _ _ m1).1 h]
    clear u v w h m1 e
    generalize a%2+b%2+c%2 = p
    split <;> omega
  have p : 1 ≤ a%2+b%2+c%2 := by
    rw [Nat.add_mod (a+b) c,Nat.add_mod a b] at h
    clear u v w m1 e
    omega
  refine pay _ _ _ _ p ?_ ((change _ _ m1).2 h) n ?_
  · have := (side _ _ _ u).2 h
    have := (side _ _ _ v).2 h
    have := (side _ _ _ w).2 h
    clear u v w h m1 p e
    omega
  intro t
  obtain ⟨rfl,rfl,rfl⟩ := e t
  rfl

variable {A : List (Box (d+1))}

theorem localPrice (h : ∀ t, tally A t % 2=0) (i : Fin (d+1)) (x : Window d) :
    let P := sum3 (fun j => count (bucket A i (.omitOne j)) x % 2)
    let S := sum3 (fun j => count (bucket A i (.one j)) x % 2)
    let F := bit A (KiteFace.star i x)
    let B := singles A i
    3*F+S+bit B x ≤ P+4*NovaCover.mark B x ∧
    6*F+S ≤ 2*P+6*NovaCover.mark B x := by
  let p (v) := total (bucket A i (.omitOne v)) (vol x)
  let q (v) := count (bucket A i (.one v)) x
  have eq (v) : (p 0+p 1+p 2+q v)%2=p v%2 := by
    have k := LimeFree.balance A i v x
    have := FlareCut.evenTotal h (extendAt x i (some v))
    have t : q v %2=total (bucket A i (.one v)) (vol x)%2 := totalMod _ _
    unfold p
    simp only [sum3] at k
    omega
  have no : count (singles A i) x = 0 → q 0=0 ∧ q 1=0 ∧ q 2=0 := by
    have t (j) : q j ≤ count (singles A i) x := NovaCover.singleCount A i j x
    have := t 0;have := t 1;have := t 2;omega
  have e (j) : count (bucket A i (.omitOne j)) x%2=p j%2 := totalMod _ _
  have r := numeric _ _ _ _ _ _ _ _ (FlareCut.evenTotal (LimeFree.evenSingles h i) x)
    (eq 0) (eq 1) (eq 2) no
  simp only [NovaCover.mark,bit,LimeFree.singleTrace,sum3,e]
  exact r

theorem residues (h : ∀ t, tally A t % 2=0) (i : Fin (d+1)) :
    let F := MintChain.freeBill A i
    let P := classes A i Side.omitOne
    let S := classes A i Side.one
    let B := singles A i
    3*F+S+CometCore.weight B ≤ P+4*NovaCover.weight B ∧
    6*F+S ≤ 2*P+6*NovaCover.weight B := by
  have a := census_mono 1 1 (fun x => (localPrice h i x).1)
  have b := census_mono 1 1 (fun x => (localPrice h i x).2)
  simp only [sum3,census_add,census_mul] at a b
  exact ⟨a,b⟩

end Ternary.Opal
