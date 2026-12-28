import Ternary.PittasSplit

/-! Place the six assignments and the three-star rises into the same array. -/
namespace Ternary.Pittas
open Lower Chart
set_option maxHeartbeats 2970000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
open Koel
open Leafbird
open Stonechat
open Antwren
structure Bounds (p : Table) : Prop where
  uAB : Side (qAB p) (groupA (setB p))
  uAC : Side (qAC p) (groupA (setC p))
  uAD : Side (qAD p) (groupA (setD p))
  uBA : Side (qAB p) (groupA (setA p))
  uBC : Side (qBC p) (groupB (setC p))
  uBD : Side (qBD p) (groupB (setD p))
  uCA : Side (qAC p) (groupB (setA p))
  uCB : Side (qBC p) (groupB (setB p))
  uCD : Side (qCD p) (groupC (setD p))
  uDA : Side (qAD p) (groupC (setA p))
  uDB : Side (qBD p) (groupC (setB p))
  uDC : Side (qCD p) (groupC (setC p))

structure Matched (p : Table) (m : Shares) : Prop where
  vAB : Split (qAB p) (groupA (setB p)) (groupA (setA p)) m.AB m.BA
  vAC : Split (qAC p) (groupA (setC p)) (groupB (setA p)) m.AC m.CA
  vAD : Split (qAD p) (groupA (setD p)) (groupC (setA p)) m.AD m.DA
  vBC : Split (qBC p) (groupB (setC p)) (groupB (setB p)) m.BC m.CB
  vBD : Split (qBD p) (groupB (setD p)) (groupC (setB p)) m.BD m.DB
  vCD : Split (qCD p) (groupC (setD p)) (groupC (setC p)) m.CD m.DC

variable {p : Table}

theorem distribute (h : Trogon.High p) : ∃ m, Matched p m := by
  obtain ⟨xAB,xBA,vAB⟩ := choose_split (q:=qAB p)
    (A:=groupA (setB p)) (B:=groupA (setA p)) (by
      intro i j e
      have z := h none none (some i) (some j) (by simp) e
      simp [Trogon.Rise] at z
      exact z.symm)
  obtain ⟨xAC,xCA,vAC⟩ := choose_split (q:=qAC p)
    (A:=groupA (setC p)) (B:=groupB (setA p)) (by
      intro i j e
      have z := h none (some i) none (some j) (by simp) e
      simp [Trogon.Rise] at z
      exact z.symm)
  obtain ⟨xAD,xDA,vAD⟩ := choose_split (q:=qAD p)
    (A:=groupA (setD p)) (B:=groupC (setA p)) (by
      intro i j e
      have z := h none (some i) (some j) none (by simp) e
      simp [Trogon.Rise] at z
      exact z.symm)
  obtain ⟨xBC,xCB,vBC⟩ := choose_split (q:=qBC p)
    (A:=groupB (setC p)) (B:=groupB (setB p)) (by
      intro i j e
      have z := h (some i) none none (some j) (by simp) e
      simp [Trogon.Rise] at z
      exact z.symm)
  obtain ⟨xBD,xDB,vBD⟩ := choose_split (q:=qBD p)
    (A:=groupB (setD p)) (B:=groupC (setB p)) (by
      intro i j e
      have z := h (some i) none (some j) none (by simp) e
      simp [Trogon.Rise] at z
      exact z.symm)
  obtain ⟨xCD,xDC,vCD⟩ := choose_split (q:=qCD p)
    (A:=groupC (setD p)) (B:=groupC (setC p)) (by
      intro i j e
      have z := h (some i) (some j) none none (by simp) e
      simp [Trogon.Rise] at z
      exact z.symm)
  exact ⟨⟨xAB,xAC,xAD,xBA,xBC,xBD,xCA,xCB,xCD,xDA,xDB,xDC⟩,vAB,vAC,vAD,vBC,vBD,vCD⟩

theorem properA (u : Bounds p) (h : Trogon.High p) (v : Ltr) :
    Proper (setA p v) := by
  refine ⟨u.uBA.plates v,u.uCA.plates v,u.uDA.plates v,?_⟩
  intro e
  have z := h (some v) none none none (by simp) e
  simp [Trogon.Rise] at z
  exact z

theorem properB (u : Bounds p) (h : Trogon.High p) (v : Ltr) :
    Proper (setB p v) := by
  refine ⟨u.uAB.plates v,u.uCB.plates v,u.uDB.plates v,?_⟩
  intro e
  have z := h none (some v) none none (by simp) e
  simp [Trogon.Rise] at z
  exact z

theorem properC (u : Bounds p) (h : Trogon.High p) (v : Ltr) :
    Proper (setC p v) := by
  refine ⟨u.uAC.plates v,u.uBC.plates v,u.uDC.plates v,?_⟩
  intro e
  have z := h none none (some v) none (by simp) e
  simp [Trogon.Rise] at z
  exact z

theorem properD (u : Bounds p) (h : Trogon.High p) (v : Ltr) :
    Proper (setD p v) := by
  refine ⟨u.uAD.plates v,u.uBD.plates v,u.uCD.plates v,?_⟩
  intro e
  have z := h none none none (some v) (by simp) e
  simp [Trogon.Rise] at z
  exact z

end Ternary.Pittas
