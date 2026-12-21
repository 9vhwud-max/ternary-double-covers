import Ternary.CometPlane

namespace Ternary.CometPlane
open Active Chart Lower SupportCode AuroraDense BeaconCut
open scoped Classical
variable {n d k : Nat}
set_option maxHeartbeats 3000000

namespace Example
open Side
def P : List (Box 3) :=
 [(omitOne 2, one 0, one 0, ()), (one 1, one 1, omitOne 2, ()),
  (one 2, omitOne 2, one 1, ()), (omitOne 1, one 1, one 2, ()),
  (one 1, one 0, omitOne 0, ())]

def index : Cut → Nat
 | none => 0
 | some a => a.val+1

def plane : Cut → Nat
 | none => 0x039a
 | some a => if a=0 then 0x093a else if a=1 then 0x06f9 else 0x0c59

def q (x : Window 3) :=
  ((plane x.1) >>> (4 * index x.2.1 + index x.2.2.1)) % 2

def pivot : Window 3 := (some 1,some 0,some 0,())

def symbol (i : Fin 4) : Cut := if i=0 then none else some ⟨i.val-1,by omega⟩

theorem symbol_surj (u : Cut) : ∃ i, symbol i = u := by
  cases u with
  | none => exact ⟨0,rfl⟩
  | some i => revert i;decide

theorem same : ∀ i j k : Cut, q (i,j,k,()) = profile P (i,j,k,()) % 2 := by
  have a : ∀ i j k : Fin 4, q (symbol i,symbol j,symbol k,()) =
      profile P (symbol i,symbol j,symbol k,()) % 2 := by decide +kernel
  intro u v w
  obtain ⟨i,rfl⟩ := symbol_surj u
  obtain ⟨j,rfl⟩ := symbol_surj v
  obtain ⟨k,rfl⟩ := symbol_surj w
  exact a i j k

theorem odd : q pivot % 2 = 1 := by decide +kernel

private def atOne (u : Fin 3) : Side :=
  if u=0 then one 1 else if u=1 then omitOne 0 else omitOne 2

private def atZero (u : Fin 3) : Side :=
  if u=0 then one 0 else if u=1 then omitOne 1 else omitOne 2

private theorem choices1 (s : Side) (e : overlap (some 1) s ≠ 0) :
    ∃ u, s = atOne u := by
  cases s <;> revert e <;> decide +revert

private theorem choices0 (s : Side) (e : overlap (some 0) s ≠ 0) :
    ∃ u, s = atZero u := by
  cases s <;> revert e <;> decide +revert

theorem residual : ∀ i j k : Fin 3,
    7 ≤ planes (scar q (atOne i,atZero j,atZero k,())) := by
  decide +kernel

theorem obstruction : Cert q 5 := by
  apply strengthened (k:=4) odd
  rintro ⟨a,b,c,⟨⟩⟩ h
  simp only [pivot,oddHit,vol] at h
  obtain ⟨i,rfl⟩ := choices1 a (by intro e;simp [e] at h)
  obtain ⟨j,rfl⟩ := choices0 b (by intro e;simp [e] at h)
  obtain ⟨k,rfl⟩ := choices0 c (by intro e;simp [e] at h)
  exact Nat.succ_le_succ (residual i j k)

theorem exact : Cert (profile P) 5 ∧ P.length = 5 := by
  refine ⟨fun L p => obstruction L ?_,rfl⟩
  rintro ⟨i,j,k,⟨⟩⟩;rw [same];exact (Nat.mod_mod _ _).trans (p _)

theorem shape : weight q = 26 ∧ planes q = 8 ∧
    (∀ i, ceiling (d:=2) (fun y => q (symbol i,y)) = 2) := by decide +kernel

end Example
end Ternary.CometPlane
