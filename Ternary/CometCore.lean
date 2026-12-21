import Ternary.CometCoreWeight

/-! A low-rank separator reduction. A chord is a box that fills
the odd point set on either side of a split, not an extra hypothesis
about projections or about the dimension of the intersection. -/
namespace Ternary.CometCore
open Active Active.Refine Lower Chart SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 1700000
variable {d : Nat} {L A B U : List (Box d)}


/-- U is empty or is the one box of singly covered points. -/
structure Rooted (L U : List (Box d)) : Prop where
  width : U.length ≤ 1
  hits : ∀ t, tally L t ≤ 2
  odd : ∀ t, tally L t % 2 = tally U t

def inner (L : List (Box d)) (t : Point d) := tally L t / 2
def load (L : List (Box d)) (x : Window d) := mass x (inner L) % 2
def bill (L : List (Box d)) := census 1 1 (load L)
def Safe (L : List (Box d)) := bill L + 2^d ≤ 2^d * L.length

structure Split (L A B U : List (Box d)) : Prop where
  perm : L.Perm (A ++ B)
  left : U.length < A.length
  right : 0 < B.length
  odd : ∀ t, tally A t % 2 = tally U t

def PrimeList (L : List (Box d)) := ∀ A B U, U.length ≤ 1 → ¬Split L A B U

private theorem join (s : Split L A B U) (t : Point d) :
    tally L t = tally A t + tally B t := by
  have tp {P R : List (Box d)} (p : P.Perm R) : tally P t = tally R t := by
    induction p with
    | nil => rfl
    | cons b h ih => simp only [tally,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]
    | swap => simp only [tally,List.map_cons,List.sum_cons]; omega
    | trans _ _ i j => exact i.trans j
  rw [tp s.perm]; simp [tally]


variable {V : List (Box d)}

theorem children (h : Rooted L V) (s : Split L A B U) :
    (U.length ≤ 1 → Rooted A U) ∧ Rooted (B++U) V := by
  have e (t) : tally (B++U) t = tally B t + tally U t := by simp [tally]
  refine ⟨fun w => ⟨w,fun t => ?_,s.odd⟩,⟨h.width,fun t => ?_,fun t => ?_⟩⟩ <;>
    have a := join s t <;> have b := h.hits t <;> have c := s.odd t <;>
    have g := h.odd t <;> have f := e t <;> omega

theorem splice (s : Split L A B U) (t : Point d) :
    inner L t = inner A t + inner (B++U) t := by
  have e : tally (B++U) t = tally B t + tally U t := by simp [tally]
  have a := join s t
  have b := s.odd t
  unfold inner
  omega

theorem exchange (s : Split L A B U) : bill L ≤ bill A + bill (B++U) := by
  have p (x : Window d) : load L x ≤ load A x + load (B++U) x := by
    unfold load
    rw [funext (splice s),mass_add]; omega
  have y := census_mono 1 1 p
  rw [census_add] at y
  exact y

theorem rearrange (s : Split L A B U) (w : U.length ≤ 1) (a : Safe A) (b : Safe (B++U)) :
    Safe L := by
  have u : 2^d * U.length ≤ 2^d := by
    simpa using Nat.mul_le_mul_left (2^d) w
  have y := exchange s
  unfold Safe at *
  rw [s.perm.length_eq,List.length_append,Nat.mul_add]
  rw [List.length_append,Nat.mul_add] at b
  omega

theorem close (h : Rooted L V) : Twice (L++V) := by
  intro t
  have f : tally (L++V) t = tally L t + tally V t := by simp [tally]
  have := h.hits t
  have := h.odd t
  omega

theorem compare (h : Rooted L V) : bill L ≤ weight (L++V) + 2^d*V.length := by
  have f : tally (L++V) = fun t => 2*(inner L t + tally V t) := by
    funext t
    have a : tally (L++V) t = tally L t + tally V t := by simp [tally]
    have := h.odd t;unfold inner; omega
  have p (x : Window d) : load L x ≤ bit (L++V) x + count V x := by
    have a := totalMod V (vol x)
    change count V x % 2 = _ at a
    unfold load bit
    rw [←mass_tally,f,mass_mul,mass_add,mass_tally]
    omega
  have y := census_mono 1 1 p
  rw [census_add,census_count] at y
  exact y

/-- The weight on a list of maximum multiplicity two is paid by
its internal edges, ignoring singly covered points. -/
theorem internal (h : ∀ t, tally L t ≤ 2) : bill L ≤ 2^d*CometInd.edges L := by
  have comb (A : List (Box d)) (t : Point d) :
      2*duos A (fun b c => inter b c t) + tally A t = tally A t * tally A t := by
    induction A with
    | nil => simp [tally,duos]
    | cons b A ih =>
      have u : tally (b::A) t = hit b t + tally A t := by simp [tally]
      have v : total A (fun c => inter b c t) = hit b t * tally A t := by
        unfold inter;rw [total_scale];rfl
      rw [duos,u,v]
      rcases hitBit b t with e|e <;> rw [e] <;> grind
  have f : inner L = fun t => duos L (fun b c => inter b c t) := by
    funext t;unfold inner
    have pairEq := comb L t
    rcases (show tally L t = 0 ∨ tally L t = 1 ∨ tally L t = 2 by have := h t;omega)
      with u|u|u <;> rw [u] at pairEq ⊢ <;> omega
  have mt (A : List (Box d)) (b : Box d) (x : Window d) :
      mass x (fun t => total A (fun c => inter b c t)) = total A (trace x b) := by
    induction A with
    | nil => simpa using mass_mul x 0 (fun _ => 1)
    | cons c A ih => simp only [total_cons,mass_add,ih,trace]
  have md (A : List (Box d)) (x : Window d) :
      mass x (fun t => duos A (fun b c => inter b c t)) = duos A (trace x) := by
    induction A with
    | nil => simpa [duos] using mass_mul x 0 (fun _ => 1)
    | cons c A ih => simp only [duos,mass_add,mt,ih]
  rw [←liveCount]
  apply census_mono
  intro x
  rw [load,f,md,←pairMod]
  omega

private theorem pairsCap (L : List (Box d)) :
    2*CometInd.edges L + L.length ≤ L.length*L.length := by
  unfold CometInd.edges
  induction L with
  | nil => simp [duos]
  | cons b L ih =>
    have u := total_le L (adj b) (fun _ => 1) (fun c _ => by unfold adj; split <;> omega)
    rw [total_const,Nat.one_mul] at u
    rw [duos,List.length_cons]
    grind

theorem dense (h : Rooted L V) (pos : 0 < L.length) (u : ¬Safe L) :
    3 ≤ L.length ∧ L.length ≤ CometInd.edges L ∧
      2*(L++V).length ≤ CometInd.edges (L++V) + 2 + 6*V.length := by
  have i : L.length ≤ CometInd.edges L := by
    apply Classical.byContradiction;intro n
    have y := internal h.hits
    have w := Nat.mul_le_mul_left (2^d) (show CometInd.edges L + 1 ≤ L.length by omega)
    rw [Nat.mul_add,Nat.mul_one] at w
    unfold Safe at u;omega
  refine ⟨?_,i,?_⟩
  · have e := pairsCap L
    rcases (show L.length = 1 ∨ L.length = 2 ∨ 3 ≤ L.length by omega) with t|t|t
    · rw [t] at e i;omega
    · rw [t] at e i;omega
    · exact t
  · apply Classical.byContradiction;intro n
    have y := density (close h)
    have a := compare h
    have p : (L++V).length + CometInd.edges (L++V) + 3 + 3*V.length ≤ 3*L.length := by
      rw [List.length_append] at n ⊢;omega
    have w := Nat.mul_le_mul_left (2^d) p
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (2^d) 3,Nat.mul_left_comm (2^d) 3] at w
    unfold Safe at u
    omega

/-- In a smallest failing example even a wider, disjoint partition
of the singly covered points cannot afford the indicated saving. -/
def Rigid (L : List (Box d)) := ∀ A B U, Split L A B U →
    2^d*A.length < bill A + 2^d*U.length ∧ A.length < CometInd.edges A + U.length

def Obstruction (C V : List (Box d)) :=
    Rooted C V ∧ V.length = 1 ∧ PrimeList C ∧ Rigid C ∧ ¬Safe C ∧
      3 ≤ C.length ∧ C.length ≤ CometInd.edges C ∧
      2*(C++V).length ≤ CometInd.edges (C++V) + 2 + 6*V.length

private theorem least {L V : List (Box d)} (h : Rooted L V) (pos : 0 < L.length)
    (u : ¬Safe L) : ∃ C W : List (Box d), Rooted C W ∧ 0 < C.length ∧ ¬Safe C ∧
      C.length ≤ L.length ∧
      ∀ A U : List (Box d), Rooted A U → 0 < A.length → A.length < C.length → Safe A := by
  by_cases p : ∀ A U : List (Box d), Rooted A U → 0 < A.length → A.length < L.length → Safe A
  · exact ⟨L,V,h,pos,u,Nat.le_refl _,p⟩
  obtain ⟨A,U,a,t,y,w⟩ := (show ∃ A U : List (Box d), Rooted A U ∧ 0 < A.length ∧
      A.length < L.length ∧ ¬Safe A from by
    apply Classical.byContradiction; intro no
    exact p fun A U a t y => Classical.byContradiction fun w => no ⟨A,U,a,t,y,w⟩)
  obtain ⟨C,W,r,z,j,k,m⟩ := least a t w
  exact ⟨C,W,r,z,j,by omega,m⟩
termination_by L.length

private theorem oneRoot (h : Rooted L V) (p : PrimeList L) (k : 3 ≤ L.length) :
    V.length = 1 := by
  have w := h.width
  by_cases g : V.length = 0
  · have f := List.length_eq_zero_iff.mp g
    subst V
    cases L with
    | nil => simp at k
    | cons b A =>
      rw [List.length_cons] at k
      exfalso
      apply p A [b] [b] (by simp)
      refine ⟨?_,by simp;omega,by simp,fun t => ?_⟩
      · exact List.perm_append_comm (l₁:=[b]) (l₂:=A)
      · have y := h.odd t
        simp [tally] at y ⊢
        have := hitBit b t
        omega
  omega

theorem descent (h : Rooted L V) (pos : 0 < L.length) (u : ¬Safe L) :
    ∃ C W : List (Box d), Obstruction C W ∧ C.length ≤ L.length := by
  obtain ⟨C,W,r,z,j,k,m⟩ := least h pos u
  have e := dense r z j
  have cheap (A B U) (s : Split C A B U) : Safe (B++U) := by
    have n := s.perm.length_eq
    rw [List.length_append] at n
    have g := s.left
    have v := s.right
    exact m _ _ (children r s).2 (by rw [List.length_append];omega)
      (by rw [List.length_append];omega)
  have p : PrimeList C := by
    intro A B U w s
    have n := s.perm.length_eq
    rw [List.length_append] at n
    have g := s.left
    have v := s.right
    exact j (rearrange s w (m _ _ ((children r s).1 w) (by omega) (by omega)) (cheap A B U s))
  refine ⟨C,W,⟨r,oneRoot r p e.1,p,?_,j,e⟩,k⟩
  intro A B U s
  have a := exchange s
  have b := cheap A B U s
  have y := internal (L:=A) (fun t => by have := join s t;have := r.hits t;omega)
  unfold Safe at b j
  rw [List.length_append,Nat.mul_add] at b
  rw [s.perm.length_eq,List.length_append,Nat.mul_add] at j
  constructor
  · omega
  · apply Classical.byContradiction;intro no
    have t := Nat.mul_le_mul_left (2^d) (show CometInd.edges A + U.length ≤ A.length by omega)
    rw [Nat.mul_add] at t
    omega

theorem obstruction (h : Double L) (u : L.length ≤ 2^d) :
    ∃ C W : List (Box d), Obstruction C W ∧ C.length ≤ L.length := by
  have e : bill L = 2^d * 2^d := by
    have g : load L = bit L := by
      funext x
      have f : tally L = fun t => 2*inner L t := by
        funext t;unfold inner;rw [h]
      rw [load,bit,←mass_tally,f,mass_mul];omega
    rw [bill,g];exact full h
  have p : 0 < L.length := by
    apply Classical.byContradiction;intro n
    have f : L = [] := List.length_eq_zero_iff.mp (by omega)
    have y := internal (L:=L) (fun t => Nat.le_of_eq (h t))
    rw [f] at y e
    have z : CometInd.edges ([] : List (Box d)) = 0 := rfl
    rw [z,Nat.mul_zero,e] at y
    have := Nat.mul_pos (Nat.two_pow_pos d) (Nat.two_pow_pos d)
    omega
  have v : Rooted L [] := ⟨by simp, fun t => Nat.le_of_eq (h t), fun t => by rw [h];rfl⟩
  apply descent v p
  rw [Safe,e]
  have := Nat.mul_le_mul_left (2^d) u
  have := Nat.two_pow_pos d
  omega

end Ternary.CometCore
