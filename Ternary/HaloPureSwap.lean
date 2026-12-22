import Ternary.HaloPure

/-! Complement every singleton prefix side simultaneously. -/
namespace Ternary.HaloPure
open Lower Chart EmberPattern FlarePick DawnMix
set_option maxHeartbeats 3000000

def pairify : Side → Side
  | .one i | .omitOne i => .omitOne i

private theorem pairHit (s : Side) (i : I) :
    (pairify s).hit i%2 = (s.hit i + (2-size s))%2 := by
  cases s with
  | one a | omitOne a => revert a i;decide

private theorem scalar (s : Side) (i : I) (a t : Nat) :
    ((pairify s).hit i * a * t)%2 =
      (s.hit i * a * t + (2-size s)*a*(t%2))%2 := by
  have e : ((pairify s).hit i*a*t)%2 = ((s.hit i + (2-size s))*a*t)%2 := by
    simp only [Nat.mul_mod,pairHit,Nat.mod_mod]
  rw [e,Nat.add_mul,Nat.add_mul]
  rw [Nat.add_mod,Nat.add_mod (s.hit i * a * t) (_ * (t%2))]
  simp [Nat.mul_mod]

variable {α : Type} {A : List α} {f g h : α → Side} {m : α → Nat}
private theorem point (A : List α) (f g h : α → Side) (m : α → Nat) (i j k : I) :
    arr A (pairify ∘ f) g h m i j k%2 =
      (arr A f g h m i j k + lineVal A f g h m j k)%2 := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have e := scalar (f b) i ((g b).hit j * (h b).hit k) (m b)
    simp only [←Nat.mul_assoc] at e
    simp only [arr,lineVal,total_cons,Function.comp_apply] at ih ⊢
    omega

private theorem oneAxis (e : ∀ i j k, arr A f g h m i j k % 2 = 0) :
    ∀ i j k, arr A g h (pairify ∘ f) m i j k % 2 = 0 := by
  intro j k i
  have t : arr A g h (pairify ∘ f) m j k i = arr A (pairify ∘ f) g h m i j k := by
    unfold arr;apply congrArg (total A);funext b;ac_rfl
  rw [t,point,Nat.add_mod,←lineMod]
  have := e 0 j k;have := e 1 j k;have := e 2 j k;have := e i j k
  simp only [tri];omega

variable {d : Nat}

def swap (x : Window d) (b : Box (d+3)) : Tile :=
  (pairify (first b), pairify (second b), pairify (third b), tailVol x b)

def changed (A : List (Box (d+3))) (x : Window d) :=
  arr (A.map (swap x)) u v w rate

def debt (A : List (Box (d+3))) (x : Window d) : Array3 :=
  fun i j k => (tr A x i j k + 3*changed A x i j k)/2

variable {B M : List (Box (d+3))}

theorem changedEven (cov : Mixed B M) (x : Window d) (i j k : I) :
    changed B x i j k%2 = 0 := by
  have e (i j k) : arr B first second third (tailVol x) i j k % 2 = 0 := by
    have p : (tr B x i j k + 2*tr M x i j k)%4 = 2 := rows cov x i j k
    change tr B x i j k % 2 = 0;omega
  have t := oneAxis (oneAxis (oneAxis e)) i j k
  simpa only [changed,arr,total,List.map_map,Function.comp_def,swap,u,v,w,rate] using t

/-- No purity test on the ordinary marks: use the line parities
of the actual correction resulting from the singleton replacements. -/
theorem swapCap (cov : Mixed B M) (x : Window d) (e : Balanced (debt B x)) :
    45 ≤ 3*min (data x B + marked M (tailVol x)) 9 + 2*tax M first second third (tailVol x) := by
  have sizeTwo (s : Side) : size (pairify s) = 2 := by
    cases s with
    | one i | omitOne i => revert i;decide
  have full : wide (B.map (swap x)) u ∧ wide (B.map (swap x)) v ∧ wide (B.map (swap x)) w := by
    simp [wide,swap,u,v,w,sizeTwo]
  have a : marked (B.map (swap x)) rate = data x B := by
    simp [marked,data,total,List.map_map,Function.comp_def,swap,rate]
  refine absorb cov x (B.map (swap x)) _ e full a ?_
  intro i j k
  have := changedEven cov x i j k
  have p : (tr B x i j k + 2*tr M x i j k)%4 = 2 := rows cov x i j k
  change (changed B x i j k + 2*((tr B x i j k + 3*changed B x i j k)/2))%4 = _
  omega

private theorem closed (U V W : Array3)
    (p : Balanced U) (q : Balanced V)
    (eq : ∀ i j k, W i j k%2 = (U i j k+V i j k)%2) : Balanced W := by
  have helper (f g h : I → Nat) (z : tri f%2 = 0) (v : tri g%2 = 0)
      (e : ∀ i, h i%2 = (f i+g i)%2) : tri h%2 = 0 := by
    have := e 0;have := e 1;have := e 2;unfold tri at z v ⊢;omega
  exact ⟨fun j k => helper _ _ _ (p.1 j k) (q.1 j k) (fun i => eq i j k),
    fun i k => helper _ _ _ (p.2.1 i k) (q.2.1 i k) (fun j => eq i j k),
    fun i j => helper _ _ _ (p.2.2 i j) (q.2.2 i j) (eq i j)⟩

/-- The complement test subsumes the pure-mark test. -/
theorem ofPure (x : Window d) (z : tax B first second third (tailVol x) = 0)
    (e : Balanced (arr B first second third (fun b => tailVol x b / 2))) :
    Balanced (debt B x) := by
  let L := B.map (swap x)
  let V := arr L u v w (fun b => rate b/2)
  have sizeTwo (s : Side) : size (pairify s) = 2 := by
    cases s with
    | one i | omitOne i => revert i;decide
  have full : wide L u ∧ wide L v ∧ wide L w := by
    simp [L,wide,swap,u,v,w,sizeTwo]
  have bv : Balanced V := evenLines (m:=fun b => rate b / 2) full.1 full.2.1 full.2.2
  apply closed _ _ _ e bv;intro i j k
  unfold debt V L;clear full bv e
  have caseRule (s : Side) : size s = 1 ∨ pairify s = s := by
    cases s with
    | one a | omitOne a => revert a;decide
  induction B with
  | nil => simp [tr,changed,arr]
  | cons b B ih =>
    have ee : singles (first b) (second b) (third b) * (tailVol x b%2) +
        tax B first second third (tailVol x) = 0 := (total_cons _ _ _).symm.trans z
    have m := ih (by omega)
    have eq : (first b).hit i * (second b).hit j * (third b).hit k * (tailVol x b%2) =
        (pairify (first b)).hit i * (pairify (second b)).hit j *
          (pairify (third b)).hit k * (tailVol x b%2) := by
      by_cases n : tailVol x b%2 = 0
      · simp [n]
      have s : singles (first b) (second b) (third b) = 0 :=
        (Nat.mul_eq_zero.mp (show singles (first b) (second b) (third b) *
          (tailVol x b%2) = 0 by omega)).resolve_right n
      unfold singles at s
      rw [(caseRule (first b)).resolve_left (by omega),
        (caseRule (second b)).resolve_left (by omega),(caseRule (third b)).resolve_left (by omega)]
    have decomp (p : Nat) : p*(tailVol x b) = p*(tailVol x b%2)+2*(p*(tailVol x b/2)) := by
      rw [Nat.mul_left_comm 2,←Nat.mul_add,Nat.mod_add_div]
    simp only [tr,arr,changed,total_cons,List.map_cons,u,v,w,swap] at m ⊢
    simp only [rate] at m ⊢
    have h1 := decomp ((first b).hit i * (second b).hit j * (third b).hit k)
    have h2 := decomp ((pairify (first b)).hit i * (pairify (second b)).hit j *
      (pairify (third b)).hit k)
    omega

private def l : Side := .one 0
private def r : Side := .omitOne 0
private def halves : List (Box 3) :=
  [(.one 1,r,r,()),(.one 1,r,r,()),(.one 2,r,r,()),(.one 2,r,r,())]
private def remainder : List (Box 3) :=
  [(l,l,l,()),(l,l,r,()),(l,r,l,()),(l,r,r,()),(r,l,l,()),(r,l,r,()),(r,r,l,())]

/-- Splitting a doubled prefix pair shows strict extension. -/
theorem strict :
    Mixed halves remainder ∧
    tax halves first second third (tailVol (d:=0) ()) = 4 ∧
    Balanced (debt (d:=0) halves ()) := by
  have p : ∀ i j k : I, tally halves (i,j,k,()) + 2*tally remainder (i,j,k,()) = 2 := by
    decide +kernel
  refine ⟨?_,by decide +kernel,?_⟩
  · intro t;obtain ⟨i,j,k,z⟩ := t
    change Unit at z;cases z;exact p i j k
  · unfold Balanced;decide +kernel

end Ternary.HaloPure
