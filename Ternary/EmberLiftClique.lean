import Ternary.EmberLiftCost

/-! A strict-inequality witness for a clique of size at least five.
At each axis containing a singleton, pairwise intersection forces its
letter to lie in every side. The other axes admit a two-point test. -/
namespace Ternary.EmberLift
open DawnMix Lower CometCore SupportCode Active Active.Refine CometInd Chart Beacon
open scoped Classical
set_option maxHeartbeats 1500000
variable {d : Nat} {S M : List (Box d)}

def Clique (L : List (Box d)) := ∀ b ∈ L, ∀ c ∈ L, live b c

private theorem selfLive (b : Box d) : live b b := by
  suffices ∃ t, hit b t = 1 by
    obtain ⟨t,e⟩ := this
    exact ⟨t,by simp [inter,e]⟩
  induction d with
  | zero => exact ⟨(),rfl⟩
  | succ d ih =>
    obtain ⟨t,e⟩ := ih b.2
    have a (s : Side) : ∃ i, s.hit i = 1 := by
      cases s with
      | one i | omitOne i => revert i;decide
    obtain ⟨u,v⟩ := a b.1
    exact ⟨(u,t),by simp [hit,e,v]⟩

private theorem adjBound (b : Box d) (L : List (Box d)) :
    total L (adj b) ≤ L.length ∧ (L.length ≤ total L (adj b) → ∀ c ∈ L, live b c) := by
  induction L with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons c L ih =>
    obtain ⟨e,g⟩ := ih
    have f : adj b c ≤ 1 := by unfold adj;split <;> omega
    rw [total_cons,List.length_cons]
    refine ⟨by omega, fun w a t => ?_⟩
    rcases List.mem_cons.mp t with rfl|u
    · have h : adj b a = 1 := by omega
      unfold adj at h;split at h <;> first | assumption | contradiction
    · exact g (by omega) _ u

theorem tight (L : List (Box d)) :
    2*CometInd.edges L + L.length ≤ L.length*L.length ∧
    (L.length*L.length ≤ 2*CometInd.edges L + L.length → Clique L) := by
  unfold CometInd.edges
  induction L with
  | nil => exact ⟨Nat.le_refl _,by simp [Clique]⟩
  | cons b L ih =>
    obtain ⟨a,g⟩ := ih
    obtain ⟨v,f⟩ := adjBound b L
    rw [List.length_cons,duos,show (L.length+1)*(L.length+1) = L.length*L.length+2*L.length+1 by grind]
    refine ⟨by omega,fun e x m y n => ?_⟩
    rcases List.mem_cons.mp m with rfl|i <;> rcases List.mem_cons.mp n with rfl|j
    · exact selfLive _
    · exact f (by omega) y j
    · obtain ⟨t,u⟩ := f (by omega) x i
      exact ⟨t,by rw [inter,Nat.mul_comm];exact u⟩
    · exact g (by omega) x i y j

private def bump (x : Nat) := if x=0 then 2 else 1
private def joint (s : Cut) (u v : Side) : Nat :=
  match s with
  | none => u.hit 0*v.hit 0 + u.hit 1*v.hit 1 + u.hit 2*v.hit 2
  | some i => u.hit i * v.hit i

private theorem jointMass (s : Cut) (x : Window d) (b c : Box (d+1)) :
    trace (d:=d+1) (s,x) b c = joint s b.1 c.1 * trace x b.2 c.2 := by
  have f (i : Fin 3) (t : Point d) :
      inter b c (i,t) = b.1.hit i*c.1.hit i*inter b.2 c.2 t := by
    change b.1.hit i * hit b.2 t * (c.1.hit i * hit c.2 t) = _
    unfold inter;ac_rfl
  cases s with
  | none =>
    change mass x (fun t => inter b c (0,t)) + mass x (fun t => inter b c (1,t)) + mass x (fun t => inter b c (2,t)) = _
    simp only [f,mass_mul,joint,Nat.add_mul,trace]
  | some i =>
    change mass x (fun t => inter b c (i,t)) = _
    simp only [f,mass_mul,joint,trace]

private theorem axis {L : List (Box (d+1))} (cl : Clique L) (b) (k : b ∈ L) :
    ∃ i j : Fin 3, ∀ c ∈ L, ∃ u : Cut, joint u b.1 c.1 = 1 ∧
      ∀ a ∈ L, bump (c.1.hit i)*bump (c.1.hit j) ∣ overlap u a.1 := by
  by_cases p : ∃ i, ∃ c ∈ L, c.1 = .one i
  · obtain ⟨i,c,m,e⟩ := p
    have f (a) (h : a ∈ L) : a.1.hit i = 1 := by
      obtain ⟨x,v⟩ := cl c m a h
      have g : a.1.hit x.1 ≠ 0 := by
        intro z;apply v;change hit c x * (a.1.hit x.1 * hit a.2 x.2) = 0;rw [z,Nat.zero_mul,Nat.mul_zero]
      have z : x.1 = i := by
        apply Classical.byContradiction;intro no
        apply v;change c.1.hit x.1 * hit c.2 x.2 * hit a x = 0;rw [e];simp [Side.hit,no]
      rw [z] at g
      have y (s : Side) (j) : s.hit j ≠ 0 → s.hit j = 1 := by
        cases s <;> simp only [Side.hit] <;> split <;> decide
      exact y _ _ g
    refine ⟨i,i,fun a n => ⟨some i,?_,fun w v => ?_⟩⟩
    · simp [joint,f _ n,f _ k]
    · simp [bump,f _ n]
  · have q (a) (n : a ∈ L) : ∃ i, a.1 = .omitOne i := by
      cases e : a.1 with
      | one i => exact False.elim (p ⟨i,a,n,e⟩)
      | omitOne i => exact ⟨i,rfl⟩
    obtain ⟨i,e⟩ := q b k
    have aux : ∀ i : Fin 3, ∃ j l : Fin 3, ∀ m : Fin 3, ∃ u ∈ [none,some 0,some 1,some 2],
        joint u (.omitOne i) (.omitOne m) = 1 ∧
        ∀ r : Fin 3, bump ((Side.omitOne m).hit j)*bump ((Side.omitOne m).hit l) ∣
          overlap u (.omitOne r) := by decide +kernel
    obtain ⟨j,l,w⟩ := aux i
    refine ⟨j,l,fun a n => ?_⟩
    obtain ⟨m,h⟩ := q a n
    obtain ⟨u,_,f,g⟩ := w m
    refine ⟨u,by rw [e,h];exact f,fun c v => ?_⟩
    obtain ⟨r,s⟩ := q c v
    rw [h,s];exact g r

private theorem bumpMul (a b : Nat) : bump (a*b) ∣ bump a * bump b := by
  by_cases k : a=0
  · simp [bump,k];exact Nat.dvd_mul_right _ _
  by_cases n : b=0
  · simp [bump,n,k]
  simp [bump,Nat.mul_ne_zero k n]

private theorem probes (cl : Clique S) (b) (m : b ∈ S) :
    ∃ x y : Point d, ∀ c ∈ S, ∃ z : Window d, trace z b c = 1 ∧
      ∀ a ∈ S, bump (hit c x)*bump (hit c y) ∣ vol z a := by
  induction d with
  | zero =>
    exact ⟨(),(),fun c _ => ⟨(),rfl,fun _ _ => show 1 ∣ 1 by decide⟩⟩
  | succ d ih =>
    let A : List (Box d) := S.map fun b => b.2
    have n (a) (u : a ∈ S) : a.2 ∈ A := List.mem_map.mpr ⟨a,u,rfl⟩
    have k : Clique A := by
      intro v f w g
      obtain ⟨a,r,rfl⟩ := List.mem_map.mp f
      obtain ⟨c,s,rfl⟩ := List.mem_map.mp g
      obtain ⟨x,j⟩ := cl a r c s
      refine ⟨x.2,fun no => j ?_⟩
      rw [inter,hit,hit,show a.1.hit x.1 * hit a.2 x.2 * (c.1.hit x.1 * hit c.2 x.2) =
        a.1.hit x.1*c.1.hit x.1*inter a.2 c.2 x.2 by unfold inter;ac_rfl,no,Nat.mul_zero]
    obtain ⟨x,y,e⟩ := ih k b.2 (n b m)
    obtain ⟨i,j,g⟩ := axis cl b m
    refine ⟨(i,x),(j,y),fun c s => ?_⟩
    obtain ⟨z,a,h⟩ := e c.2 (n c s)
    obtain ⟨u,r,t⟩ := g c s
    refine ⟨(u,z),by rw [jointMass u z b c,r,a],fun w p => ?_⟩
    change bump (c.1.hit i * hit c.2 x)*bump (c.1.hit j*hit c.2 y) ∣ overlap u w.1 * vol z w.2
    apply Nat.dvd_trans _ (Nat.mul_dvd_mul (t w p) (h w.2 (n w p)))
    rw [show bump (c.1.hit i) * bump (c.1.hit j) *
        (bump (hit c.2 x)*bump (hit c.2 y)) =
        (bump (c.1.hit i)*bump (hit c.2 x)) * (bump (c.1.hit j)*bump (hit c.2 y)) by ac_rfl]
    exact Nat.mul_dvd_mul (bumpMul ..) (bumpMul ..)

theorem strictWindow {b : Box d} {L : List (Box d)} (h : Twice (b::L))
    (cl : Clique (b::L)) (u : 4 < L.length) :
    ∃ z : Window d, bit (b::L) z = 0 ∧ 0 < duos (b::L) (lit z) := by
  obtain ⟨x,y,a⟩ := probes cl b List.mem_cons_self
  have v : ∃ c ∈ L, hit c x = 0 ∧ hit c y = 0 := by
    apply Classical.byContradiction;intro no
    have f := total_le L (fun _ => 1) (fun c => hit c x+hit c y) (fun c p => by
      have e : ¬(hit c x=0 ∧ hit c y=0) := fun q => no ⟨c,p,q⟩
      omega)
    rw [total_const,Nat.one_mul,total_plus] at f
    change L.length ≤ tally L x + tally L y at f
    have r (t : Point d) : hit b t + tally L t ≤ 2 := by
      have k := h t;change hit b t + tally L t = 0 ∨ hit b t + tally L t = 2 at k
      omega
    have := r x;have := r y;omega
  obtain ⟨c,r,j,k⟩ := v
  obtain ⟨z,e,n⟩ := a c (List.mem_cons_of_mem _ r)
  have g (A : List (Box d)) (w : ∀ b ∈ A, 4 ∣ vol z b) : 4 ∣ total A (vol z) := by
    induction A with
    | nil => exact Nat.dvd_zero _
    | cons b A ih =>
      rw [total_cons]
      exact Nat.dvd_add (w _ List.mem_cons_self) (ih (fun _ m => w _ (List.mem_cons_of_mem _ m)))
  rw [j,k] at n
  have v := Nat.mod_eq_zero_of_dvd (g _ n)
  refine ⟨z,by unfold bit;omega,?_⟩
  have q := CometInd.member (lit z b) r
  rw [lit,e] at q;rw [duos];omega

end Ternary.EmberLift
