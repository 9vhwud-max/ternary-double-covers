import Ternary.AntwrenCancel

/-! Use one of two schedules according to the price and high neighbours of the four-star corner. -/
namespace Ternary.Antwren
open Lower Chart
set_option maxHeartbeats 2960000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
open Koel
open Leafbird
open Stonechat
abbrev Table := Trogon.Field

def setA (p : Table) : Group := fun u x y z => p (some u) x y z
def setB (p : Table) : Group := fun u x y z => p x (some u) y z
def setC (p : Table) : Group := fun u x y z => p x y (some u) z
def setD (p : Table) : Group := fun u x y z => p x y z (some u)

def qAB (p : Table) : Plate := fun x y => p none none x y
def qAC (p : Table) : Plate := fun x y => p none x none y
def qAD (p : Table) : Plate := fun x y => p none x y none
def qBC (p : Table) : Plate := fun x y => p x none none y
def qBD (p : Table) : Plate := fun x y => p x none y none
def qCD (p : Table) : Plate := fun x y => p x y none none

structure Shares where
  AB : Mat
  AC : Mat
  AD : Mat
  BA : Mat
  BC : Mat
  BD : Mat
  CA : Mat
  CB : Mat
  CD : Mat
  DA : Mat
  DB : Mat
  DC : Mat

structure Ledger (p : Table) (m : Shares) : Prop where
  uA : Bundle (p none none none none) (sq m.BA) (sq m.CA) (sq m.DA) (setA p)
  uB : Bundle (p none none none none) (sq m.AB) (sq m.CB) (sq m.DB) (setB p)
  uC : Bundle (p none none none none) (sq m.AC) (sq m.BC) (sq m.DC) (setC p)
  uD : Bundle (p none none none none) (sq m.AD) (sq m.BD) (sq m.CD) (setD p)
  vAB : Account (qAB p) (groupA (setB p)) (groupA (setA p)) (sq m.AB) (sq m.BA)
  vAC : Account (qAC p) (groupA (setC p)) (groupB (setA p)) (sq m.AC) (sq m.CA)
  vAD : Account (qAD p) (groupA (setD p)) (groupC (setA p)) (sq m.AD) (sq m.DA)
  vBC : Account (qBC p) (groupB (setC p)) (groupB (setB p)) (sq m.BC) (sq m.CB)
  vBD : Account (qBD p) (groupB (setD p)) (groupC (setB p)) (sq m.BD) (sq m.DB)
  vCD : Account (qCD p) (groupC (setD p)) (groupC (setC p)) (sq m.CD) (sq m.DC)

variable {p : Table} {m : Shares}

attribute [local irreducible] Cap Cost

theorem positive (h : Ledger p m) (w : 0<p none none none none) : False := by
  have aA := normal h.uA w
  have aB := normal h.uB w
  have aC := normal h.uC w
  have aD := normal h.uD w
  unfold GroupCost at aA aB aC aD
  exact cancellation (r:=3) (s:=3) (t:=3) (f:=2) (g:=2)
    aA aB aC aD
    (plain h.vAB w) (plain h.vAC w) (plain h.vAD w)
    (plain h.vBC w) (plain h.vBD w) (plain h.vCD w)

theorem pointed (h : Ledger p m) (w : ∀ i, 2≤p none none none (some i)) : False := by
  have aA := regular h.uA
  have aB := regular h.uB
  have aC := regular h.uC
  have aD := special h.uD w
  unfold GroupCost at aA aB aC aD
  exact cancellation (r:=0) (s:=1) (t:=2) (f:=0) (g:=1)
    aA aB aC aD
    (plain_hot h.vAB (w 0)) (plain_hot h.vAC (w 0)) (plain_cold h.vAD)
    (plain_hot h.vBC (w 0)) (plain_cold h.vBD) (plain_cold h.vCD)

end Ternary.Antwren
