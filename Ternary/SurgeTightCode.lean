import Ternary.SurgeTightBlock
namespace Ternary.Active.Refine.Foot.Offset.SurgeT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

private theorem encoder (g : Fin d → Nat) (s : Fin d → Cut) (bit : ∀ k, g k ≤ 1) :
    ∃ E : (Window d → Nat) → Block (sumI g),
      (∀ f h, E (fun x => (f x + h x) % 2) = join (E f) (E h)) ∧
      ∀ f, (∀ x, f x ≤ 1) → (∀ x, f x ≠ 0 → SpanT.area g s x) →
        (∀ k, g k=1 → ∀ x, allAt k f x=0 ∨ allAt k f x=2) →
        census 1 1 f = wt (E f) := by
  induction d with
  | zero =>
    refine ⟨fun f => decide (f () % 2 = 1),?_,?_⟩
    · intro f h
      change (decide ((f () + h ()) % 2 % 2 = 1)) = Bool.xor (decide (f () % 2 = 1)) (decide (h () % 2 = 1))
      by_cases a : f ()%2=1 <;> by_cases b : h ()%2=1 <;> simp [a,b] <;> omega
    intro f bound _ _
    have := bound ()
    change f () = Bool.toNat (decide (f () % 2=1))
    rcases (by omega : f ()=0 ∨ f ()=1) with e|e <;> rw [e] <;> decide
  | succ n ih =>
    let G (k : Fin n) := g k.succ
    let S (k : Fin n) := s k.succ
    obtain ⟨E,add,eval⟩ := ih G S (fun k => bit _)
    let cut (f : Window (n+1) → Nat) (u : Cut) (x : Window n) := f (u,x)
    have sub (f : Window (n+1) → Nat) (bin : ∀ x, f x ≤ 1)
        (sup : ∀ x, f x ≠ 0 → SpanT.area g s x)
        (par : ∀ k, g k=1 → ∀ x, allAt k f x=0 ∨ allAt k f x=2) (u) :
        census 1 1 (cut f u) = wt (E (cut f u)) :=
      eval _ (fun x => bin _) (fun x t k => sup (u,x) t k.succ) (fun k e x => par k.succ e (u,x))
    have off (f : Window (n+1) → Nat) (sup : ∀ x, f x ≠ 0 → SpanT.area g s x)
        (u : Cut) (e : ¬(if g 0=0 then u=s 0 else u≠none)) : census 1 1 (cut f u)=0 := by
      have o (x) : cut f u x = 0 := Classical.byContradiction fun p => e (sup (u,x) p 0)
      rw [funext o,census_const,Nat.zero_mul]
    have row (f : Window (n+1) → Nat) : census 1 1 f =
        census 1 1 (cut f none) + (census 1 1 (cut f (some 0)) +
        census 1 1 (cut f (some 1)) + census 1 1 (cut f (some 2))) := by
      rw [census];simp only [Nat.one_mul,census_add];rfl
    rw [sumI,Nat.add_comm (g 0)]
    by_cases z : g 0=0
    · rw [z]
      refine ⟨fun f => E (cut f (s 0)),fun f h => add (cut f (s 0)) (cut h (s 0)),?_⟩
      intro f bin sup par
      rw [←sub f bin sup par (s 0),row]
      have o (u) (e : u≠s 0) : census 1 1 (cut f u)=0 := off f sup u (by simpa [z])
      cases eq : s 0 with
      | none => simp [o _ (by simp [eq] : some 0≠s 0),o _ (by simp [eq] : some 1≠s 0),o _ (by simp [eq] : some 2≠s 0)]
      | some v =>
        have e := o none (by simp [eq])
        rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl
        · rw [o (some 1) (by simp [eq]),o (some 2) (by simp [eq])];omega
        · rw [o (some 0) (by simp [eq]),o (some 2) (by simp [eq])];omega
        · rw [o (some 0) (by simp [eq]),o (some 1) (by simp [eq])];omega
    have t : g 0=1 := by have := bit 0;omega
    rw [t]
    refine ⟨fun f => (E (cut f (some 0)),E (cut f (some 1))),?_,?_⟩
    · intro f h
      exact Prod.ext (add (cut f (some 0)) (cut h (some 0))) (add (cut f (some 1)) (cut h (some 1)))
    intro f bin sup par
    have third : cut f (some 2) = fun x => (cut f (some 0) x + cut f (some 1) x)%2 := by
      funext x
      have c := par 0 t (none,x)
      have o : f (none,x)=0 := Classical.byContradiction fun a => by
        have := sup (none,x) a 0
        change (if g 0=0 then none=s 0 else (none : Cut)≠none) at this
        simp [t] at this
      change f (none,x) + (cut f (some 0) x + cut f (some 1) x + cut f (some 2) x)=0 ∨
        f (none,x) + (cut f (some 0) x + cut f (some 1) x + cut f (some 2) x)=2 at c
      have : cut f (some 2) x ≤ 1 := bin _
      omega
    rw [row,off f sup none (by simp [t]),Nat.zero_add,sub f bin sup par,sub f bin sup par,sub f bin sup par,third,add]
    rfl

theorem forbidden (g : Fin d → Nat) (s : Fin d → Cut) (bit : ∀ k, g k ≤ 1) (cnt : sumI g=4)
    (f : Window d → Nat) (bin : ∀ x, f x ≤ 1)
    (sup : ∀ x, f x ≠ 0 → SpanT.area g s x)
    (par : ∀ k, g k=1 → ∀ x, allAt k f x=0 ∨ allAt k f x=2) :
    census 1 1 f ≠ 52 := by
  obtain ⟨E,_,eval⟩ := encoder g s bit
  rw [eval f bin sup par]
  have t : ∀ x : Block (sumI g), wt x ≠ 52 := by rw [cnt];exact no52
  exact t _

end Ternary.Active.Refine.Foot.Offset.SurgeT
