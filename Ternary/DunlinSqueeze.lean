import Ternary.DunlinWide

/-! An integer squeeze for the second moment of the pair ranks. -/
namespace Ternary.Dunlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

open Falcon

set_option maxHeartbeats 2800000 in
theorem squeeze {a b c t e u v : Nat} (h : 6≤3*a+2*b)
    (rP : 6722352≤25704*a+29904*b+31920*c+30624*t+25536*e+17280*u+7680*v)
    (rU : 1551312≤16632*a+17136*b+15456*c+11520*t+6336*e+1920*u+0*v)
    (rp : 1465776≤15048*a+15760*b+14272*c+10656*t+5952*e+1920*u+0*v)
    (rx : 80514≤3627*a+3158*b+1708*c+600*t+192*e+0*u+0*v)
    (ry : 88074≤3447*a+3118*b+1988*c+792*t+128*e+0*u+0*v)
    (s : 1482≤151*a+110*b+44*c+8*t)
    (z : 1202≤131*a+102*b+28*c+8*t)
    (p : (a+2*b+4*c+8*t+16*e)%32=6) :
    282740<5630*a+4092*b+2808*c+1776*t+992*e+448*u+128*v := by
  apply Nat.lt_of_not_ge; intro k
  have g : 312096*a+215616*b+136560*c+75936*t+33984*e+9600*u≤10242048 := by omega
  clear k rP
  have i : 228936*a+129936*b+59280*c+18336*t+2304*e≤2485488 := by omega
  have j : 236856*a+136816*b+65200*c+22656*t+4224*e≤2913168 := by omega
  have a0 : a=0 := by clear p g rp rU; omega
  subst a
  have b0 : b=3 ∨ b=5 := by clear g rp rU; omega
  rcases b0 with B|B <;> subst b
  · have C : c=22 ∨ c=24 := by clear g rp rU; omega
    rcases C with C|C <;> subst c
    · have T : t=35 := by clear g rp rU; omega
      have E : e=65 := by omega
      omega
    · have T : t=28 := by clear g rp rU; omega
      omega
  · have C : c=13 := by clear p g rp rU; omega
    have T : t=47 := by clear g rp rU; omega
    omega

end Ternary.Dunlin
