import Ternary.RealMixed
import Ternary.PairTheorem

/-! Extend a Boolean subcube indicator from ordinary words to all
windows using only the transverse parity of the field. -/
namespace Ternary.Active.Refine.Cascade.Wall
open Chart Lower Foot.Mixed
variable {d : Nat}

def binWin (x : Window d) := ∀ j, axis x j = some 0 ∨ axis x j = some 1
def binPt (p : Point d) := ∀ j, axis p j ≠ 2

private theorem win_cons (u : Cut) (x : Window d) :
    binWin (d:=d+1) (u,x) ↔ (u=some 0 ∨ u=some 1) ∧ binWin x := by
  constructor
  · exact fun h => ⟨h 0,fun j => h j.succ⟩
  · rintro ⟨a,b⟩ i
    cases i using Fin.cases
    · exact a
    · next j => exact b j

private theorem pt_cons (v : Fin 3) (p : Point d) :
    binPt (d:=d+1) (v,p) ↔ v ≠ 2 ∧ binPt p := by
  constructor
  · exact fun h => ⟨h 0,fun j => h j.succ⟩
  · rintro ⟨a,b⟩ i
    cases i using Fin.cases
    · exact a
    · next j => exact b j

theorem binary_lift (f : Window d → Nat)
    (line : ∀ x i, f (put x i none) = sum3 (fun v => f (put x i (some v))))
    (base : ∀ p : Point d, f (pointWindow p) % 2 = 1 ↔ binPt p)
    (x : Window d) : f x % 2 = 1 ↔ binWin x := by
  induction d with
  | zero => exact ⟨fun _ j => Fin.elim0 j,fun _ => (base ()).mpr (fun j => Fin.elim0 j)⟩
  | succ n ih =>
    obtain ⟨u,y⟩ := x
    have val (v : Fin 3) (a : v ≠ 2) : f (some v,y) % 2 = 1 ↔ binWin y := by
      apply ih (fun z => f (some v,z)) (fun z i => line (some v,z) i.succ)
      intro p
      change f (pointWindow (n:=n+1) (v,p)) % 2 = 1 ↔ _
      exact (base (v,p)).trans ((pt_cons v p).trans (and_iff_right a))
    have two (z : Window n) : f (some 2,z) % 2 = 0 := by
      have zero : ∀ {m : Nat} (g : Window m → Nat),
          (∀ x i, g (put x i none) = sum3 (fun v => g (put x i (some v)))) →
          (∀ p : Point m, g (pointWindow p) % 2 = 0) → ∀ x, g x % 2 = 0 := by
        intro m
        induction m with
        | zero => exact fun g _ b _ => b ()
        | succ k ih =>
          rintro g l b ⟨w,t⟩
          have c (a : Fin 3) : g (some a,t) % 2 = 0 :=
            ih (fun x => g (some a,x)) (fun x i => l (some a,x) i.succ)
              (fun p => b (a,p)) t
          cases w
          · have r : g (none,t) = sum3 (fun a => g (some a,t)) := l (none,t) 0
            rw [r,sum3]; have := c 0; have := c 1; have := c 2; omega
          · exact c _
      apply zero (fun t => f (some 2,t)) (fun t i => line (some 2,t) i.succ)
      intro p
      have h := base (2,p)
      rw [pt_cons] at h
      change f (pointWindow (n:=n+1) (2,p)) % 2 = 0
      omega
    rw [win_cons]
    cases u with
    | none =>
      have r : f (none,y) = sum3 (fun a => f (some a,y)) := line (none,y) 0
      rw [r,sum3]
      have a := val 0 (by decide); have b := val 1 (by decide); have c := two y
      simp only [reduceCtorEq,false_or,false_and,iff_false]
      by_cases h : binWin y
      · have := a.mpr h; have := b.mpr h; omega
      have := mt a.mp h; have := mt b.mp h; omega
    | some v =>
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl
      · simp [val 0 (by decide)]
      · simp [val 1 (by decide)]
      simp [two,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]

theorem ordinary_of_bin (x : Window d) (h : binWin x) :
    ∃ p : Point d, binPt p ∧ x = pointWindow p := by
  induction d with
  | zero => exact ⟨(),fun j => Fin.elim0 j,rfl⟩
  | succ n ih =>
    obtain ⟨u,y⟩ := x
    obtain ⟨a,b⟩ := (win_cons u y).mp h
    obtain ⟨p,c,rfl⟩ := ih y b
    rcases a with rfl|rfl
    · exact ⟨(0,p),(pt_cons _ p).mpr ⟨by decide,c⟩,rfl⟩
    exact ⟨(1,p),(pt_cons _ p).mpr ⟨by decide,c⟩,rfl⟩

end Ternary.Active.Refine.Cascade.Wall
