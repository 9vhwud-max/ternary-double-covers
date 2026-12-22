import Ternary.EmberPatternPlane

namespace Ternary.EmberPattern
open Lower Chart DawnMix
set_option maxHeartbeats 2500000
variable {d n : Nat}

/-- A new prefix axis is sliced at each of its three letters. -/
def face (i : I) : List (Box (d+1)) → List (Box d)
  | [] => []
  | b::L => if b.1.hit i = 1 then b.2 :: face i L else face i L

theorem faceMass (i : I) (L : List (Box (d+1))) (x : Point d) :
    tally (face i L) x = tally L (i,x) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have z : b.1.hit i = 0 ∨ b.1.hit i = 1 := by
      cases b.1 with
      | one v | omitOne v => clear ih;revert v i;decide
    rw [face,show tally (b::L) (i,x) = b.1.hit i * hit b.2 x + tally L (i,x) by rfl,←ih]
    rcases z with e|e <;> simp [e,tally]

private theorem split (i : I) {A S M : List (Box (d+1))} (h : Mixed (A++S) M) :
    Mixed (face i A ++ face i S) (face i M) := by
  intro t
  rw [Cycle.count_join,faceMass,faceMass,faceMass,←Cycle.count_join A S (i,t)]
  exact h _

/-- Sum of a tail weight across all three restrictions. -/
theorem priceFace (L : List (Box (d+1))) (g : Box d → Nat) :
    tri (fun i => total (face i L) g) = total L (fun b => size b.1 * g b.2) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have e (i : I) : total (face i (b::L)) g =
        b.1.hit i * g b.2 + total (face i L) g := by
      have z : b.1.hit i = 0 ∨ b.1.hit i = 1 := by
        cases b.1 with
        | one v | omitOne v => revert v i;decide
      rcases z with e|e <;> simp [face,e]
    simp only [tri,e,total_cons,size] at ih ⊢
    grind

/-- Dimension d+3+n: first n+3 coordinates have common side size a. -/
def same (a : Nat) : (n : Nat) → Box (d+3+n) → Prop
  | 0,b => size b.1 = a ∧ size b.2.1 = a ∧ size b.2.2.1 = a
  | n+1,b => size b.1 = a ∧ same a n b.2

def band (a : Nat) (n : Nat) (A : List (Box (d+3+n))) := ∀ b ∈ A, same (d:=d) a n b

private theorem facePairs {A : List (Box (d+3+(n+1)))} (p : band (d:=d) 2 (n+1) A)
    (i : I) : band (d:=d) 2 n (face i A) := by
  induction A with
  | nil => intro b m;contradiction
  | cons b L ih =>
    have q := ih (fun c m => p c (List.mem_cons_of_mem b m))
    have h := p b List.mem_cons_self
    rw [same] at h
    rw [face];split
    · intro c m
      rcases List.mem_cons.mp m with rfl|m
      · exact h.2
      · exact q _ m
    exact q

private theorem pairLen {A : List (Box (d+3+(n+1)))} (p : band (d:=d) 2 (n+1) A) :
    tri (fun i => (face i A).length) = 2*A.length := by
  have g := priceFace A (fun _ => 1)
  simp only [total_const,Nat.one_mul,Nat.mul_one] at g
  rw [g]
  clear g
  induction A with
  | nil => rfl
  | cons b L ih =>
    have a := ih (fun c m => p c (List.mem_cons_of_mem b m))
    have h := p b List.mem_cons_self
    rw [same] at h
    rw [total_cons,h.1,a,List.length_cons]
    omega

/-- Ordinary exterior boxes pay prefix volume times two plus the
number of tail pairs. Masks pay twice prefix volume. -/
def unit (mask : Bool) : (n : Nat) → Box (d+3+n) → Nat
  | 0,b => prefixSize b * (if mask then 2 else 2+pairs (tail b))
  | n+1,b => size b.1 * unit mask n b.2

def chargeBand (n : Nat) (S M : List (Box (d+3+n))) :=
  total S (unit (d:=d) false n) + total M (unit (d:=d) true n)

private theorem chargeZero (S M : List (Box (d+3))) :
    chargeBand (d:=d) 0 S M = 2*(DawnMix.cost S + DawnMix.cost M) + debt S := by
  have e (b : Box (d+3)) : unit (d:=d) false 0 b =
      2*prefixSize b + prefixSize b*pairs (tail b) := by rw [unit];simp [Nat.mul_add];grind
  have f (b : Box (d+3)) : unit (d:=d) true 0 b = 2*prefixSize b := by rw [unit];simp;grind
  rw [chargeBand,funext e,funext f,total_plus,total_scale,total_scale,price,price,debt]
  unfold prefixSize;omega

private theorem chargeStep (S M : List (Box (d+3+(n+1)))) :
    tri (fun i => chargeBand (d:=d) n (face i S) (face i M)) =
      chargeBand (d:=d) (n+1) S M := by
  have f (a b : I → Nat) : tri (fun i => a i + b i) = tri a + tri b := by
    simp only [tri];omega
  unfold chargeBand
  exact (f (fun i => total (face i S) (unit (d:=d) false n))
    (fun i => total (face i M) (unit (d:=d) true n))).trans
      (congr (congrArg Nat.add (priceFace S (unit (d:=d) false n)))
        (priceFace M (unit (d:=d) true n)))

theorem allBands (n : Nat) {A S M : List (Box (d+3+n))}
    (h : Mixed (A++S) M) (p : band (d:=d) 2 n A) :
    18*3^n*2^d ≤ 2*2^n*A.length + chargeBand (d:=d) n S M ∧
    6*3^n*2^d ≤ chargeBand (d:=d) n S M := by
  induction n with
  | zero =>
    have e : Pairs A := fun b m => p b m
    have a := variablePrice h e
    have f := residualPrice h e
    rw [chargeZero]
    omega
  | succ n ih =>
    have a (i : I) := ih (split i h) (facePairs p i)
    have b := a 0;have c := a 1;have e := a 2
    have z := congrArg (2*2^n * ·) (pairLen p)
    have u := chargeStep (d:=d) (n:=n) S M
    simp only [tri] at z u
    rw [Nat.pow_succ, Nat.pow_succ]
    grind

private theorem pointBand (n : Nat) (b : Box (d+3+n)) (p : same (d:=d) 1 n b) :
    unit (d:=d) true n b = 2 := by
  induction n with
  | zero =>
    rw [same] at p
    rw [unit,prefixSize,p.1,p.2.1,p.2.2]
    rfl
  | succ n ih =>
    rw [same] at p
    rw [unit,p.1,ih _ p.2]

theorem masks (n : Nat) {A M : List (Box (d+3+n))}
    (h : Mixed A M) (p : band (d:=d) 2 n A) (q : band (d:=d) 1 n M) :
    9*3^n*2^d ≤ 2^n*A.length + M.length ∧ 3*3^n*2^d ≤ M.length := by
  have e : total M (unit (d:=d) true n) = 2*M.length := by
    clear h
    induction M with
    | nil => rfl
    | cons b M ih =>
      have y := pointBand n b (q b List.mem_cons_self)
      rw [total_cons,y,ih (fun c m => q c (List.mem_cons_of_mem b m)),List.length_cons]
      omega
  have x := allBands (A:=A) (S:=[]) (M:=M) n (by simpa using h) p
  rw [chargeBand,total_nil,Nat.zero_add,e] at x
  grind

theorem amplify (n : Nat) {A M : List (Box (d+3+n))}
    (h : Mixed A M) (p : band (d:=d) 2 n A) (q : band (d:=d) 1 n M) :
    (2^n+2)*3^(n+1)*2^d ≤ 2^n*(A.length+M.length) := by
  obtain ⟨x,y⟩ := masks n h p q
  have g := Nat.mul_le_mul_left (2^n-1) y
  obtain ⟨w,z⟩ := Nat.exists_eq_add_of_le (Nat.two_pow_pos n)
  rw [Nat.pow_succ]
  rw [z] at x g ⊢
  simp only [Nat.add_sub_cancel_left] at g
  grind

end Ternary.EmberPattern
