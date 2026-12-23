import Ternary.QuartzReserve

/-! A four-way induction allowing arbitrarily many axes with
one absent pair type. The other axes must have only pairs.
The test on the price is homogeneous, so losses on different
children are rounded before they are combined. -/
namespace Ternary.Quartz
open Lower Chart SupportCode Active Active.Refine Active.Refine.Foot
open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Carrier
open Beacon
set_option maxHeartbeats 2600000
variable {d : Nat} {A : List (Box d)} {x : Window d} {i : Fin d}

open HaloAxis HaloLiftAxis
variable {M : List (Box d)}

def Sparse (A : List (Box d)) :=
  ∀ i, (∀ b ∈ A, ∃ v, axis b i=.omitOne v) ∨ ∃ v, ∀ b ∈ A, axis b i ≠ .omitOne v

def Rule (n a b : Nat) := ∀ s g : Nat, 0 < s → s ≤ n →
    (∀ k : Nat, 6*2^(k+1)*(s+g)+3*2^(k+1) ≤ rate k s) → a*g ≤ b*s

theorem eighteenRule : Rule 18 17 2 := by
  intro s g lo hi k
  have t := k 2
  change 48*(s+g)+24 ≤ (39+s)*s at t
  have e : ∀ v : Fin 19, (39+v.val)*v.val ≤ 48*(v.val+3)+23 := by decide +kernel
  have l : ∀ v : Fin 17, (39+v.val)*v.val ≤ 48*(v.val+2)+23 := by decide +kernel
  have u : ∀ v : Fin 9, (39+v.val)*v.val ≤ 48*v.val+23 := by decide +kernel
  have e1 : (39+s)*s ≤ 48*(s+3)+23 := e ⟨s,by omega⟩
  by_cases o : 17 ≤ s
  · omega
  have e2 : (39+s)*s ≤ 48*(s+2)+23 := l ⟨s,by omega⟩
  by_cases y : 9 ≤ s
  · omega
  have e3 : (39+s)*s ≤ 48*s+23 := u ⟨s,by omega⟩
  omega

private theorem pureLift {n a b : Nat} (r : Rule n a b) (p : FlareCut.Balanced A)
    (q : ∀ i, ∀ c ∈ A, ∃ v, axis c i=.omitOne v) (h : Fills A M) (size : A.length ≤ n) :
    a*2^d ≤ a*M.length+(a+b)*A.length := by
  by_cases bad : A.length+M.length ≤ 2^d
  · by_cases pos : 0 < A.length
    · obtain ⟨g,eq⟩ := Nat.exists_eq_add_of_le bad
      have t := r A.length g pos size (by
        intro k
        have e := pureBound p (fun c m => (complete c).mpr (fun i => q i c m)) pos h bad k
        rw [eq,Nat.mul_add,Nat.mul_add] at e
        rw [Nat.mul_add]
        omega)
      rw [eq,Nat.mul_add,Nat.mul_add,Nat.add_mul];omega
    have z : A=[] := List.length_eq_zero_iff.mp (by omega)
    subst A
    have e (x : Window d) : 1 ≤ count M x := by
      have := h x
      simpa [NovaCover.mark,CometCore.bit,count] using this
    have a1 := census_mono 1 1 e
    rw [census_count,census_const,Nat.one_mul,show 1+3*1=2*2 by rfl,Nat.mul_pow] at a1
    have := Nat.mul_le_mul_left a (Nat.le_of_mul_le_mul_left a1 (Nat.two_pow_pos d))
    omega
  have := Nat.mul_le_mul_left a (Nat.le_of_not_ge bad)
  rw [Nat.mul_add] at this
  rw [Nat.add_mul];omega

theorem lowered {A : List (Box (d+1))} {B : List (Box d)}
    (p : Sparse A) (i : Fin (d+1)) (h : ∀ b ∈ B, ∃ c ∈ A, b=shrink c i) : Sparse B := by
  intro j
  obtain ⟨k,t⟩ := Peak.lift i j
  rcases p k with u|⟨v,u⟩
  · left;intro b m;obtain ⟨c,e,rfl⟩ := h _ m;rw [t];exact u c e
  right;refine ⟨v,?_⟩
  intro b m;obtain ⟨c,e,rfl⟩ := h _ m;rw [t];exact u c e

theorem singlesSparse {A : List (Box (d+1))} (p : Sparse A) (i : Fin (d+1)) :
    Sparse (singles A i) := by
  refine lowered p i ?_
  intro b m
  obtain ⟨c,g,y⟩ := List.mem_flatMap.mp m
  exact ⟨c,g,(List.mem_replicate.mp y).2⟩

theorem singlesFill {A M : List (Box (d+1))} (p : FlareCut.Balanced A)
    (h : Fills A M) (i : Fin (d+1)) (v : Fin 3) (z : ∀ b ∈ A, axis b i ≠ .omitOne v) :
    Fills (singles A i) (singles M i) := by
  have e : KiteCore.bucket A i (.omitOne v) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b m
    obtain ⟨c,g,_⟩ := List.mem_map.mp m
    exact z c (List.mem_filter.mp g).1 (of_decide_eq_true (List.mem_filter.mp g).2)
  intro x
  have u := NovaCover.point p i v x
  rw [e,show count [] x=0 from rfl] at u
  have y := h (KiteFace.star i x)
  rw [NovaCover.freeCount] at y;omega

private theorem add {a c T : Nat} {f u n m : Nat} {y z : Fin 3 → Nat}
    (x : f+sum3 y=2*n) (v : u+sum3 z=2*m)
    (free : a*T ≤ a*u+c*f) (fixed : ∀ j, a*T ≤ a*z j+c*y j) :
    a*(T*2) ≤ a*m+c*n := by
  have e := congrArg (fun i => c*i) x
  have q := congrArg (fun i => a*i) v
  have := fixed 0;have := fixed 1;have := fixed 2
  simp only [sum3,Nat.mul_add,Nat.mul_left_comm _ 2] at e q
  rw [←Nat.mul_assoc];omega

theorem lift {n a b : Nat} (r : Rule n a b) (p : FlareCut.Balanced A)
    (q : Sparse A) (h : Fills A M) (size : A.length ≤ n) :
    a*2^d ≤ a*M.length+(a+b)*A.length := by
  induction d with
  | zero => exact pureLift r p (fun i => Fin.elim0 i) h size
  | succ d ih =>
    by_cases e : ∀ i, ∀ c ∈ A, ∃ v, axis c i=.omitOne v
    · exact pureLift r p e h size
    obtain ⟨i,v,z⟩ : ∃ i v, ∀ c ∈ A, axis c i ≠ .omitOne v := by
      apply Classical.byContradiction;intro no
      exact e fun i => (q i).resolve_right (fun ⟨v,g⟩ => no ⟨i,v,g⟩)
    rw [Nat.pow_succ]
    refine add (NovaCover.lengths A i) (NovaCover.lengths M i)
      (ih (LimeFree.evenSingles p i) (singlesSparse q i) (singlesFill p h i v z)
        (by rw [LimeProfile.singles];exact Nat.le_trans (Peak.capAxis A i) size)) ?_
    intro j
    refine ih (LimeProfile.fixed p i j) (lowered q i ?_) ?_ (Nat.le_trans (Peak.capFace A i j) size)
    · intro b m
      obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
      exact ⟨c,(List.mem_filter.mp k).1,rfl⟩
    intro x
    rw [←NovaCover.fixedMark,←NovaCover.fixedCount]
    exact h _

end Ternary.Quartz
