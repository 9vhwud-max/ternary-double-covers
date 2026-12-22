import Ternary.Gale

/-! Monochromatic active edges can be priced separately at each tail
window. Neither side of the cut is required to have common pair axes. -/
namespace Ternary.HaloLift
open Lower Chart DawnMix EmberPattern FlarePick SupportCode Beacon CometInd GaleTie
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2200000
variable {d : Nat}

def extend (u : Window 3) (x : Window d) : Window (d+3) :=
  (u.1,u.2.1,u.2.2.1,x)

def front (b : Box (d+3)) : Box 3 := (b.1,b.2.1,b.2.2.1,())

theorem mark (b : Box (d+3)) (x : Window d) :
    census 1 1 (fun u => vol (extend u x) b % 2) = 8*(tailVol x b % 2) := by
  have e (u : Window 3) :
      vol (extend u x) b % 2 = (tailVol x b % 2)*(vol u (front b)%2) := by
    have a : vol (extend u x) b = tailVol x b * vol u (front b) := by
      simp only [extend,vol,tailVol,tail,front,Nat.mul_one]
      ac_rfl
    rw [a,Nat.mul_mod]
    rcases (show tailVol x b%2=0 ∨ tailVol x b%2=1 by omega) with p|p <;> simp [p]
  rw [funext e,census_mul,Nat.mul_comm]
  exact congrArg (· * (tailVol x b % 2)) (odd_count (front b))

noncomputable def active (x : Window d) (b c : Box (d+3)) :=
  if live b c then lit x (tail b) (tail c) else 0

private theorem project {b c a : Box (d+3)} (h : live b c) (e : inter b c = hit a) :
    inter (tail b) (tail c) = hit (tail a) := by
  obtain ⟨⟨i,j,k,t⟩,v⟩ := h
  have one (s : Side) (w : Letter) : s.hit w ≤ 1 := by
    cases s <;> simp [Side.hit] <;> split <;> omega
  have ones (b : Box (d+3)) : b.1.hit i * b.2.1.hit j * b.2.2.1.hit k ≤ 1 :=
    Nat.mul_le_mul (Nat.mul_le_mul (one _ _) (one _ _)) (one _ _)
  have v' := v
  rw [e] at v'
  have r (b : Box (d+3)) (y : Point d) :
      hit b (i,j,k,y) = (b.1.hit i * b.2.1.hit j * b.2.2.1.hit k) * hit (tail b) y := by
    simp only [hit,tail,Nat.mul_assoc]
  rw [r] at v'
  have ha : a.1.hit i * a.2.1.hit j * a.2.2.1.hit k = 1 := by
    have := ones a;apply Classical.byContradiction; intro z;rw [show a.1.hit i * a.2.1.hit j * a.2.2.1.hit k = 0 by omega] at v'
    simp at v'
  funext y
  have m := congrFun e (i,j,k,y)
  unfold inter at m
  rw [r b,r c,r a,ha] at m
  have w (u : Box (d+3)) (z : hit u (i,j,k,t) ≠ 0) :
      u.1.hit i * u.2.1.hit j * u.2.2.1.hit k = 1 := by
    rw [r] at z;have := ones u
    apply Classical.byContradiction;intro q
    rw [show u.1.hit i * u.2.1.hit j * u.2.2.1.hit k=0 by omega] at z
    simp at z
  have z := (congrFun e (i,j,k,t)).trans (r a t)
  have u : inter b c (i,j,k,t) ≠ 0 := by
    rw [z];exact v'
  unfold inter at u
  rw [w b (fun q => u (by rw [q,Nat.zero_mul])),w c (fun q => u (by rw [q,Nat.mul_zero]))] at m
  simpa only [Nat.one_mul,inter] using m

theorem edge (b c : Box (d+3)) (x : Window d) :
    census 1 1 (fun u => lit (extend u x) b c) = 8*active x b c := by
  by_cases h : live b c
  · obtain ⟨a,e⟩ := meet h
    simp only [active,ite_eq_left h,lit,trace,e,project h e,mass_hit]
    exact mark a x
  simp [vanished h,active,h,census_const]

variable {L M A B : List (Box (d+3))}

private theorem vertexSum (L : List (Box (d+3))) (x : Window d) :
    census 1 1 (fun u => total L (fun b => vol (extend u x) b % 2)) =
      8*data x L := by
  unfold data EmberPattern.marked
  induction L with
  | nil => simp [census_const]
  | cons b L ih =>
    simp only [total_cons,census_add,mark,ih,Nat.mul_add]

private theorem rowSum (b : Box (d+3)) (L : List (Box (d+3))) (x : Window d) :
    census 1 1 (fun u => total L (lit (extend u x) b)) =
      8*total L (active x b) := by
  induction L with
  | nil => simp [census_const]
  | cons c L ih =>
    simp only [total_cons,census_add,edge,ih,Nat.mul_add]

theorem edgeSum (L : List (Box (d+3))) (x : Window d) :
    census 1 1 (fun u => duos L (lit (extend u x))) =
      8*duos L (active x) := by
  induction L with
  | nil => simp [duos,census_const]
  | cons b L ih =>
    simp only [duos,census_add,rowSum,ih,Nat.mul_add]

private theorem sumPerm {α : Type} {P R : List α} (e : P.Perm R) (f : α → Nat) :
    total P f = total R f := by
  induction e with
  | nil => rfl
  | cons b _ ih => rw [total_cons,total_cons,ih]
  | swap => simp only [total_cons];omega
  | trans _ _ a b => exact a.trans b

def form (A M : List (Box (d+3))) (x : Window d) :=
  census 1 1 (fun u => total (A++M) (vol (extend u x))%2)

theorem formBound (A M : List (Box (d+3))) (x : Window d) :
    form A M x ≤ 8*(data x A + data x M) := by
  have a : data x (A++M) = data x A + data x M := by simp [data,EmberPattern.marked,total]
  rw [←a,←vertexSum];apply census_mono
  intro u;rw [←totalMod];omega

def joint (A B : List (Box (d+3))) (x : Window d) :=
  census 1 1 (fun u =>
    (duos A (lit (extend u x)) + duos B (lit (extend u x)))%2)

noncomputable def mono (A B : List (Box (d+3))) (x : Window d) :=
  duos A (active x) + duos B (active x)

theorem jointBound (A B : List (Box (d+3))) (x : Window d) :
    joint A B x ≤ 8*mono A B x := by
  rw [mono,Nat.mul_add,←edgeSum,←edgeSum,←census_add]
  apply census_mono;intro u;omega

theorem duality (h : Mixed L M) (p : L.Perm (A++B)) (x : Window d) :
    form A M x + joint A B x = 64 ∧ form B M x + joint A B x = 64 := by
  have e (t) : tally A t + tally B t + 2*tally M t = 2 := by
    rw [←Cycle.count_join]
    have a : tally L t = tally (A++B) t := sumPerm p (fun c => hit c t)
    rw [←a];exact h _
  have r (y : Window (d+3)) :
      total (A++M) (vol y)%2 + (duos A (lit y) + duos B (lit y))%2 = 1 ∧
      total (B++M) (vol y)%2 + (duos A (lit y) + duos B (lit y))%2 = 1 := by
    have a := congrArg (Lower.mass y) (funext e)
    rw [mass_add,mass_add,mass_mul,mass_tally,mass_tally,mass_tally] at a
    have := mass_two y
    have := FlareCut.signedRule (A:=A) (B:=B) (fun t => by have := e t;omega) y
    have t (U) : total (U++M) (vol y) = total U (vol y) + total M (vol y) := by
      simp [total]
    rw [t,t];omega
  constructor
  · rw [form,joint,←census_add,funext (fun u => (r (extend u x)).1),census_const]
  rw [form,joint,←census_add,funext (fun u => (r (extend u x)).2),census_const]

theorem tailCut (h : Mixed L M) (p : L.Perm (A++B)) (x : Window d) :
    8 + max (data x A) (data x B) ≤ qty L M x + mono A B x := by
  have q : qty L M x = data x A + data x B + data x M := by
    have r : data x L = data x (A++B) := sumPerm p (fun c => tailVol x c % 2)
    change data x L + data x M = _
    rw [r];simp [data,EmberPattern.marked,total]
  have := duality h p x
  have := formBound A M x
  have := formBound B M x
  have := jointBound A B x
  omega

/-- An occurrence cut can be chosen independently at each tail window. -/
structure Split (L : List (Box (d+3))) where
  left : List (Box (d+3))
  right : List (Box (d+3))
  perm : L.Perm (left++right)

abbrev Plan (L : List (Box (d+3))) := Window d → Split L

def reward (P : Plan L) (x : Window d) :=
  max (data x (P x).left) (data x (P x).right)

noncomputable def fee (P : Plan L) (x : Window d) :=
  mono (P x).left (P x).right x

theorem invoice (h : Mixed L M) (P : Plan L) (x : Window d) :
    8 + reward P x ≤ qty L M x + fee P x :=
  tailCut h (P x).perm x

theorem shortfall (h : Mixed L M) (P : Plan L) :
    Gale.shortage L M ≤ census 1 1 (fun x => fee P x - (reward P x + 1)) := by
  apply census_mono;intro x
  have := invoice h P x;omega

theorem full (h : Mixed L M) (P : Plan L)
    (a : census 1 1 (fee P) ≤ census 1 1 (reward P)) :
    2^(d+3) ≤ L.length+M.length := by
  have z := census_mono 1 1 (invoice h P)
  rw [census_add,census_const,census_add,quantity,show 1+3*1=2*2 by rfl,Nat.mul_pow] at z
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.pow_add 2 d 3];grind

def weight (x : Window d) := 20*stars x-4*d

def weighted (f : Window d → Nat) := census 1 1 fun x => weight x*f x

private theorem clip (d s q v u : Nat) (h : 8+v ≤ q+u) :
    4*d*q + 160*s + (20*s-4*d)*v ≤
      20*(s*q) + 32*d + (4*d-20*s)*q + (20*s-4*d)*u := by
  by_cases w : 4*d ≤ 20*s
  · have := Nat.mul_le_mul_left (20*s-4*d) h
    have e : 4*d-20*s=0 := by omega
    have r := congrArg (·*q) (show 20*s-4*d+4*d=20*s by omega)
    have j := congrArg (·*8) (show 20*s-4*d+4*d=20*s by omega)
    rw [e];grind
  have := congrArg (·*q) (show 4*d-20*s+20*s=4*d by omega)
  rw [show 20*s-4*d=0 by omega];grind

theorem transport (lo : Floor (d+2)) (h : Mixed L M) (P : Plan L) :
    128*d*4^d + weighted (reward P) ≤
      16*d*2^d*(L.length+M.length) + weighted (fee P) +
        census 1 1 (fun x => (4*d-20*stars x)*qty L M x) := by
  have a := census_mono 1 1 (fun x =>
    clip d (stars x) (qty L M x) (reward P x) (fee P x) (invoice h P x))
  simp only [census_add,census_const,census_mul,quantity,show 1+3*1=4 by rfl] at a
  have b := faceBound lo h
  have m := (moments d).1
  unfold weighted weight
  grind

theorem envelope (lo : Floor (d+2)) (h : Mixed L M) (P : Plan L) (y : Nat) :
    256*y*d*4^d + 2*y*weighted (reward P) ≤
      (32*y*d + 100*d+y*y)*2^d*(L.length+M.length) +
        2*y*weighted (fee P) + 8*y*d*2^d*(rare L+rare M) := by
  have := Nat.mul_le_mul_left (2*y) (transport lo h P)
  have := truncate L M y
  grind

theorem halfPercent (lo : Floor (d+2)) (h : Mixed L M) (P : Plan L)
    (big : 65536 ≤ d)
    (budget : 5*weighted (fee P) ≤ 5*weighted (reward P) + d*4^d) :
    199*2^(d+3) ≤ 200*(L.length+M.length) := by
  by_cases u : L.length+M.length ≤ 8*2^d
  · have a := envelope lo h P 2560
    have b := Nat.mul_le_mul_left (100*d+2560*2560)
      (Nat.mul_le_mul_left (2^d) u)
    have c := Nat.mul_le_mul_left (d*2^d) (Gale.rareBound h (by omega))
    have e := Nat.mul_le_mul_right (4^d) big
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < d by omega) (Nat.two_pow_pos d))
    rw [Nat.pow_add 2 d 3]
    rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at a e budget
    grind
  rw [Nat.pow_add 2 d 3];omega

def red (x : Window d) (b : Box (d+3)) := tailVol x b % 2 == 1

def parityPlan (L : List (Box (d+3))) : Plan L := fun x =>
  ⟨L.filter (red x),L.filter (fun b => !red x b),(List.filter_append_perm (red x) L).symm⟩

noncomputable def litBoth (L : List (Box (d+3))) (x : Window d) :=
  duos ((parityPlan L x).left) (active x)

noncomputable def darkBoth (L : List (Box (d+3))) (x : Window d) :=
  duos ((parityPlan L x).right) (active x)

private theorem classify (L : List (Box (d+3))) (x : Window d) :
    data x (L.filter (red x)) = data x L ∧
    (L.filter (red x)).length = data x L ∧
    data x (L.filter (fun b => !red x b)) = 0 := by
  unfold data EmberPattern.marked
  induction L with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b L ih =>
    rcases (show tailVol x b%2=0 ∨ tailVol x b%2=1 by omega) with a|a
    · have r : red x b = false := by simp [red,a]
      simp [r,a,ih.1,ih.2.1,ih.2.2]
    have r : red x b = true := by simp [red,a]
    simp [r,a,ih.1,ih.2.1,ih.2.2,Nat.add_comm]

theorem allReward (L : List (Box (d+3))) (x : Window d) :
    reward (parityPlan L) x = data x L := by
  obtain ⟨a,_,b⟩ := classify L x
  change max (data x (L.filter (red x))) (data x (L.filter (fun b => !red x b))) = _
  rw [a,b];omega

theorem parityCost (h : Mixed L M) (x : Window d) :
    8 ≤ data x M + litBoth L x + darkBoth L x := by
  have a := invoice h (parityPlan L) x
  rw [allReward] at a
  change 8+data x L ≤ data x L+data x M + (litBoth L x + darkBoth L x) at a
  omega

private theorem pairCapacity (U : List (Box (d+3))) (x : Window d) :
    2*duos U (active x) + U.length ≤ U.length*U.length := by
  induction U with
  | nil => simp [duos]
  | cons b U ih =>
    have t := total_le U (active x b) (fun _ => 1) (by intro c _;unfold active lit;split <;> omega)
    rw [total_const,Nat.one_mul] at t
    rw [duos,List.length_cons];grind

theorem brightCap (L : List (Box (d+3))) (x : Window d) :
    2*litBoth L x + data x L ≤ data x L * data x L := by
  have t := pairCapacity (L.filter (red x)) x
  rw [(classify L x).2.1] at t;exact t

/-- In the seven-mark shortfall only counts four, five and six
need any term beyond all-dark edges. -/
def band (k : Nat) := if k = 4 ∨ k = 5 then 2 else if k = 6 then 1 else 0

theorem dirty (h : Mixed L M) (x : Window d) :
    7-qty L M x ≤ (darkBoth L x-1) + band (data x L) := by
  have a := parityCost h x
  have c := brightCap L x
  change 7-(data x L + data x M) ≤ _
  by_cases b : data x L ≤ 4
  · have z : data x L = 0 ∨ data x L = 1 ∨ data x L = 2 ∨
        data x L = 3 ∨ data x L = 4 := by omega
    rcases z with e|e|e|e|e <;> rw [e] at c ⊢ <;> simp [band] <;> omega
  unfold band;split
  · omega
  split <;> omega

theorem dirtySum (h : Mixed L M) :
    Gale.shortage L M ≤ census 1 1 (fun x => darkBoth L x-1) +
      census 1 1 (fun x => band (data x L)) := by
  rw [←census_add];exact census_mono 1 1 (dirty h)

theorem clear (h : Mixed L M)
    (a : ∀ x, data x L ≤ 3 → darkBoth L x = 0)
    (b : ∀ x, 4 ≤ data x L → 8 ≤ qty L M x) :
    2^(d+3) ≤ L.length+M.length := by
  have k (x) : 8 ≤ qty L M x := by
    by_cases e : 4 ≤ data x L
    · exact b x e
    have t := parityCost h x
    rw [a x (by omega)] at t
    change 8 ≤ data x L + data x M
    have c := brightCap L x
    have z : data x L = 0 ∨ data x L = 1 ∨ data x L = 2 ∨ data x L = 3 := by omega
    rcases z with e|e|e|e <;> rw [e] at c ⊢ <;> omega
  have z := census_mono 1 1 k
  rw [census_const,quantity,show 1+3*1=2*2 by rfl,Nat.mul_pow] at z
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.pow_add 2 d 3];grind

noncomputable def allowance (L : List (Box (d+3))) (x : Window d) :=
  min (band (data x L)) (litBoth L x - data x L)

theorem refined (h : Mixed L M) :
    Gale.shortage L M ≤ census 1 1 (fun x => darkBoth L x-1) +
      census 1 1 (allowance L) := by
  rw [←census_add];apply census_mono
  intro x
  have a := dirty h x
  have b := parityCost h x
  change 7 - (data x L + data x M) ≤ _ at a ⊢
  unfold allowance;omega

theorem alwaysPaid (h : Mixed L M) (P : Plan L)
    (e : ∀ x, fee P x ≤ reward P x + 1) :
    Gale.shortage L M = 0 := by
  have z (x) : fee P x - (reward P x+1) = 0 := by have := e x;omega
  have a := shortfall h P
  rw [funext z,census_const,Nat.zero_mul] at a;omega

theorem preclude (h : Mixed L M)
    (e : ∀ x, data x L ≤ 7 →
        litBoth L x + darkBoth L x ≤ data x L) :
    2^(d+3) ≤ L.length+M.length := by
  have k (x) : 8 ≤ qty L M x := by
    have t := parityCost h x
    change 8 ≤ data x L + data x M
    by_cases b : data x L ≤ 7
    · have := e x b;omega
    omega
  have z := census_mono 1 1 k
  rw [census_const,quantity,show 1+3*1=2*2 by rfl,Nat.mul_pow] at z
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.pow_add 2 d 3];grind

end Ternary.HaloLift
