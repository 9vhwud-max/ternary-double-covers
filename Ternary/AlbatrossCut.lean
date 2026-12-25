import Ternary.AlbatrossGate

/-! The test holds at any blank axis, with the actual triple counts. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Sora (Hub)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
open Zinc (Keeps Five)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}
theorem singles (L : List (Box 5)) (ij : i≠j) {u : Fin 4} (g : Keeps i j u) :
    Spruce.Rib (Xi L j) (Xij L i j)
      (Xi (restrictList L i 0) u) (Xi (restrictList L i 1) u) (Xi (restrictList L i 2) u) := by
  simp only [← Zinc.one_eq L _ ij g]
  exact ⟨Y_sum L i j ij,Y_cap L i j ij 0,Y_cap L i j ij 1,Y_cap L i j ij 2⟩

def outside (L : List (Box 5)) (j k l s : Fin 5) : Ten :=
  ⟨Xi L j,Xi L k,Xi L l,Xi L s,Xij L j k,Xij L j l,Xij L j s,
    Xij L k l,Xij L k s,Xij L l s⟩

def inside (L : List (Box 5)) (i j k l s : Fin 5) : Ten :=
  ⟨Xij L i j,Xij L i k,Xij L i l,Xij L i s,
    Spruce.tri L i j k,Spruce.tri L i j l,Spruce.tri L i j s,
    Spruce.tri L i k l,Spruce.tri L i k s,Spruce.tri L i l s⟩

theorem actual (L : List (Box 5)) (fr : Five s i j k l)
    {a b c d : Fin 4} (aj : Keeps i j a) (bk : Keeps i k b)
    (cl : Keeps i l c) (ds : Keeps i s d) :
    Join (outside L j k l s) (inside L i j k l s)
      (label (restrictList L i 0) a b c d) (label (restrictList L i 1) a b c d)
      (label (restrictList L i 2) a b c d) := by
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,_⟩ := fr
  exact ⟨singles L ij aj,singles L ik bk,singles L il cl,singles L si.symm ds,
    Spruce.restrict_rib L aj bk ij ik jk,Spruce.restrict_rib L aj cl ij il jl,
    Spruce.restrict_rib L aj ds ij si.symm sj.symm,Spruce.restrict_rib L bk cl ik il kl,
    Spruce.restrict_rib L bk ds ik si.symm sk.symm,Spruce.restrict_rib L cl ds il si.symm sl.symm⟩

theorem face_rule (H : Hub L s o) (fr : Five s i j k l) :
    gate (outside L j k l s) (inside L i j k l s)=true := by
  obtain ⟨d,a,b,c,ds,aj,bk,cl,dj,ak,al,dk,dl,bl,_⟩ := Zinc.remaining fr
  have f := Zinc.frame_intro ak al dj bl dk.symm dl.symm
  have z (v : Z) : C (restrictList L i v) 0=0 := by
    have u := one_cut L i v; rw [H.noPoints,H.rest i fr.1.symm] at u
    omega
  have r (v : Z) := honest (restrict_double H.double i v) (z v) f
  exact (actual L fr aj bk cl ds).allowed (r 0) (r 1) (r 2)

end Ternary.Albatross
