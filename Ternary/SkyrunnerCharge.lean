import Ternary.PlumeletInterior

/-! Counting witnesses which are unique on a prescribed list. -/
namespace Ternary.Skyrunner
open Cycle Lift
set_option maxHeartbeats 6750000
set_option maxRecDepth 6756

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing Waterdove Chinwing Plumelet
variable {d : Nat} {L : List Tile} {b : Tile} {x y : Pt}

theorem inject {X : List Pt} (n : X.Nodup)
    (f : ∀ x∈X, ∃ b∈L, ¬Canonical b ∧ inc b x=1 ∧ ∀ y∈X, inc b y=1 → x=y) :
    X.length ≤ (L.map irregular).sum := by
  induction X generalizing L with
  | nil => exact Nat.zero_le _
  | cons x X ih =>
    obtain ⟨r,p⟩ := List.nodup_cons.mp n
    obtain ⟨b,k,m,_,g⟩ := f x (by simp)
    have z := List.perm_cons_erase k
    have t : ∀ y∈X, ∃ c∈L.erase b, ¬Canonical c ∧ inc c y=1 ∧ ∀ u∈X, inc c u=1 → y=u := by
      intro y l
      have w := List.mem_cons_of_mem x l
      obtain ⟨c,v,h,q,j⟩ := f y w
      have e : c≠b := by
        intro u
        subst c
        have a := g y w q
        exact r (a.symm ▸ l)
      exact ⟨c,(List.mem_cons.mp (z.mem_iff.mp v)).resolve_left e,h,q,
        fun _ m => j _ (List.mem_cons_of_mem _ m)⟩
    have u := ih p t
    rw [transport irregular z,List.map_cons,List.sum_cons,
      show irregular b=1 by simp [irregular,m],List.length_cons]
    omega

structure Close (d : Nat) (L : List Tile) : Prop where
  dim : 6 ≤ d
  cover : Exact d L
  sym : Symmetric L
  short : (L.map irregular).sum < 2*d

theorem of_small (t : 6≤d) (x : Exact d L) (y : Symmetric L)
    (m : L.length < 2*2^d+d) : Close d L := ⟨t,x,y,near t x y m⟩

theorem found (v : Close d L) {i j k : Nat} (e : i+j+k=d) (p : Profile i j k x)
    (u : value d L i j k < 2) : ∃ b∈L, inc b x=1 ∧ ¬Canonical b ∧ Narrow b := by
  have y : x.length=d := by rw [←point_counts,p.1,p.2.1,p.2.2,e]
  have a : score d L x<2 := by rw [by_profile p]; exact u
  obtain ⟨b,l,r,n⟩ := shortage v.cover v.sym y a
  have t := v.dim
  exact ⟨b,l,r,n,(shape (by omega) v.cover v.sym l).resolve_left n⟩

end Ternary.Skyrunner
