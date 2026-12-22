import Ternary.DawnDim

/-! Removing a constant axis scales odd trace weights by exactly two. -/
namespace Ternary.DawnDim
open Lower Chart CometCore
open scoped Classical
set_option maxHeartbeats 1200000

variable {α : Type} {d k : Nat} {L : List α}

def LocalRule (L : List α) (f : (α → Nat) → Nat) :=
  f (fun _ => 0) = 0 ∧ ∀ x y, (∀ a ∈ L, x a = y a) → f x = f y

def test (b : α → Box d) (f : (α → Nat) → Nat) (t : Point d) :=
  f (fun a => hit (b a) t)

def score (b : α → Box d) (f : (α → Nat) → Nat) : Nat :=
  census 1 1 (fun x => mass x (test b f) % 2)

private def act (s : α → Side) (f : (α → Nat) → Nat) (i : Fin 3) (x : α → Nat) :=
  f (fun a => (s a).hit i * x a)

private def all (s : α → Side) (f : (α → Nat) → Nat) (x : α → Nat) :=
  act s f 0 x + act s f 1 x + act s f 2 x

private theorem decomp (b : α → Box d) (s : α → Side) (f : (α → Nat) → Nat) :
    score (d:=d+1) (fun a => (s a,b a)) f =
    score b (all s f) + (score b (act s f 0) + score b (act s f 1) + score b (act s f 2)) := by
  unfold score
  conv => lhs; rw [census]
  unfold test all act
  simp only [Nat.one_mul, mass, hit, mass_add,census_add]

private theorem actLocal (s : α → Side) {f : (α → Nat) → Nat} (h : LocalRule L f) (i : Fin 3) :
    LocalRule L (act s f i) := by
  constructor
  · simpa [act] using h.1
  intro x y q
  exact h.2 _ _ (fun a m => by rw [q a m])

private theorem allLocal (s : α → Side) {f : (α → Nat) → Nat} (h : LocalRule L f) :
    LocalRule L (all s f) := by
  constructor
  · simp [all,(actLocal s h _).1]
  intro x y q
  simp [all,(actLocal s h _).2 _ _ q]

private theorem oddSide (s : Side) :
    (s.hit 0 + s.hit 1 + s.hit 2)%2 + (s.hit 0 % 2 + s.hit 1 % 2 + s.hit 2 % 2) = 2 := by
  cases s with | one i | omitOne i => revert i;decide

private theorem fixed (b : α → Box d) (s : α → Side) (r : Side) (p : ∀ a ∈ L, s a = r)
    {f : (α → Nat) → Nat} (h : LocalRule L f) :
    score (d:=d+1) (fun a => (s a,b a)) f = 2 * score b f := by
  have a (i : Fin 3) (x : α → Nat) : act s f i x = r.hit i * f x := by
    have z : r.hit i = 0 ∨ r.hit i = 1 := by cases r <;> simp [Side.hit] <;> grind
    have w : act s f i x = f (fun a => r.hit i * x a) :=
      h.2 _ _ (fun a m => by rw [p a m])
    rw [w]
    rcases z with e|e <;> simp [e,h.1]
  unfold score
  rw [census,←census_mul]
  apply congrArg
  funext x
  have q (i : Fin 3) : (fun t : Point d => test (d:=d+1) (fun a => (s a,b a)) f (i,t)) =
      fun t => r.hit i * test b f t := funext (fun t => a i (fun a => hit (b a) t))
  simp only [mass,Nat.one_mul,q,mass_mul]
  let z := mass x (test b f)
  have w := oddSide r
  generalize r.hit 0 = j at *
  generalize r.hit 1 = k at *
  generalize r.hit 2 = l at *
  change (j*z+k*z+l*z)%2+(j*z%2 + k*z%2 + l*z%2)=2*(z%2)
  rw [←Nat.add_mul,←Nat.add_mul]
  simp only [Nat.mul_mod _ z 2]
  rcases (show z%2=0 ∨ z%2=1 by omega) with g|g <;> rw [g] <;> simp <;> omega

structure Compression (L : List α) (b : α → Box d) (c : α → Box k) : Prop where
  lift : ∀ t, ∃ x, ∀ a ∈ L, hit (c a) t = hit (b a) x
  scale : ∀ f, LocalRule L f → 2^k * score b f = 2^d * score c f

private theorem extend {b : α → Box d} {c : α → Box k} (h : Compression L b c) (s : α → Side) :
    Compression (d:=d+1) (k:=k+1) L (fun a => (s a,b a)) (fun a => (s a,c a)) := by
  constructor
  · intro t
    obtain ⟨x,g⟩ := h.lift t.2
    exact ⟨(t.1,x),fun a m => by simp [hit,g a m]⟩
  intro f p
  rw [decomp,decomp,Nat.pow_succ,Nat.pow_succ]
  have e := h.scale _ (allLocal s p)
  have a := h.scale _ (actLocal s p 0)
  have u := h.scale _ (actLocal s p 1)
  have v := h.scale _ (actLocal s p 2)
  grind

private theorem shrink {b : α → Box d} {c : α → Box k} (h : Compression L b c)
    (s : α → Side) (r : Side) (p : ∀ a ∈ L, s a = r) :
    Compression (d:=d+1) L (fun a => (s a,b a)) c := by
  constructor
  · intro t
    obtain ⟨x,g⟩ := h.lift t
    obtain ⟨i,y⟩ := sideSome r
    exact ⟨(i,x),fun a m => by simp [hit,p a m,y,g a m]⟩
  intro f y
  rw [fixed b s r p y,Nat.pow_succ]
  have := h.scale _ y
  grind

theorem compress (b : α → Box d) (q : ∃ a, a ∈ L) :
    ∃ k, ∃ c : α → Box k, k = width L b ∧ Compression L b c := by
  induction d with
  | zero =>
    exact ⟨0,b,rfl,fun t => ⟨t,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  | succ d ih =>
    let s (a : α) := (b a).1
    let f (a : α) := (b a).2
    obtain ⟨k,c,e,h⟩ := ih f
    have z : width L b = (if Varies L s then 1 else 0) + width L f := by
      unfold width;rw [sumI];rfl
    by_cases v : Varies L s
    · exact ⟨k+1,_,by rw [z,ite_eq_left v,e];omega,extend h s⟩
    obtain ⟨a,m⟩ := q
    have p (b : α) (g : b ∈ L) : s b = s a :=
      Classical.byContradiction fun ne => v ⟨b,g,a,m,ne⟩
    exact ⟨k,c,by rw [z,ite_eq_right v,Nat.zero_add,e],shrink h s (s a) p⟩

end Ternary.DawnDim
