import Ternary.CedarEight

/-! Normalize any full blank axis of the matching, retaining the size of that specific cut. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option synthInstance.maxSize 512
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

variable {L : List (Box 5)} {i j k l : Fin 5}

theorem low_mass (L : List (Box 5)) : Birch.wt (low L) = C L 2 :=
  Birch.edge_sum L (by unfold Five; decide +kernel : Five 4 0 1 2 3)

theorem match8 (g : low L ∈ templates) (c : C L 2 = 8) : low L = pairs8 := by
  have check : templates.filter (fun q => Birch.wt q == 8) = [pairs8] := by rfl
  have e := (low_mass L).trans c
  have u : low L ∈ templates.filter (fun q => Birch.wt q == 8) :=
    List.mem_filter.mpr ⟨g,by simp [e]⟩
  rwa [check,List.mem_singleton] at u

theorem count_cut (L : List (Box 5)) (i : Fin 5) :
    Birch.size L i = total L (fun b => 1+isPair (axis b i)) := by
  have x (v) : (restrictList L i v).length =
      total (restrictList L i v) (fun _ => 1) := by rw [total_const,Nat.one_mul]
  simp only [Birch.size,sum3,x,restrict_total,← total_plus,Nat.mul_one,side_mass]

theorem move_front (h : Double L) (e : Exceptional L) (s : Xi L 4 = 3)
    (f : Five 4 i j k l) :
    ∃ A, Double A ∧ Exceptional A ∧ Xi A 4 = 3 ∧ low A = edge L 4 i j k l ∧
      Birch.size A 0 = Birch.size L i ∧ C A 2 = C L 2 := by
  have tm (w : Box 5 → Nat) :
      total (L.map (arrange 4 i j k l)) w =
        total L (fun b => w (arrange 4 i j k l b)) := by
    clear h e s
    induction L with
    | nil => rfl
    | cons x L ih => simp only [List.map_cons,total_cons,ih]
  refine ⟨_,permute f h,?_,?_,ordered_low f L,?_,ordered_ranks f L 2⟩
  · simpa only [Exceptional,List.length_map,ordered_ranks f] using e
  · simp only [Xi,tm,ordered_pairs f]
    exact s
  rw [count_cut,count_cut,tm]
  rfl

theorem matched_label (m : low L = pairs8) (hi : i ≠ 4) :
    ∃ j k l, Five 4 i j k l ∧ edge L 4 i j k l = pairs8 := by
  simp only [low,edge,pairs8,Prod.mk.injEq] at m
  obtain ⟨ij,ik,il,iz,jk,jl,js,kl,ks,ls⟩ := m
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · refine ⟨1,2,3,by unfold Five; decide +kernel,?_⟩
    exact Prod.ext ij (Prod.ext ik (Prod.ext il (Prod.ext iz (Prod.ext jk
      (Prod.ext jl (Prod.ext js (Prod.ext kl (Prod.ext ks ls))))))))
  · refine ⟨0,3,2,by unfold Five; decide +kernel,?_⟩
    simp only [edge,pairs8,Xij_symm L 1 0,Xij_symm L 3 2,ij,jl,jk,js,il,ik,iz,kl,ls,ks]
  · refine ⟨3,0,1,by unfold Five; decide +kernel,?_⟩
    simp only [edge,pairs8,Xij_symm L 2 0,Xij_symm L 2 1,Xij_symm L 3 0,Xij_symm L 3 1,
      kl,ik,jk,ks,il,jl,ls,ij,iz,js]
  · refine ⟨2,1,0,by unfold Five; decide +kernel,?_⟩
    simp only [edge,pairs8,Xij_symm L 3 2,Xij_symm L 3 1,Xij_symm L 3 0,
      Xij_symm L 2 1,Xij_symm L 2 0,Xij_symm L 1 0,kl,jl,il,ls,jk,ik,ks,ij,js,iz]

theorem uniform_if (blank : Blocked pairs8 0 [] (eight false))
    (hub : Blocked pairs8 4 [0,1,2,3] (eight true))
    (h : Double L) (e : Exceptional L) (s : Xi L 4 = 3)
    (m : low L = pairs8) (c : C L 2 = 8) :
    C L 3 = 14 ∧ ∀ j, Birch.size L j = 67 := by
  have cost (i) (hi : i ≠ 4) : 67 ≤ Birch.size L i := by
    have lo := (exact_faces h e.2.1 e.2.2.1 (by omega) i).1
    apply Nat.le_of_not_gt
    intro sm
    obtain ⟨j,k,l,f,eq⟩ := matched_label m hi
    obtain ⟨A,hA,eA,sA,qA,nA,cA⟩ := move_front h e s f
    obtain ⟨hard,v⟩ := plan8 hA eA (cA.trans c) false
    exact close blank hA eA sA (qA.trans eq) (by omega) (strict_nil _) v
  rcases pivot h e with ⟨i,all⟩|g
  · have t : Birch.size L i = 66 := by simp [Birch.size,sum3,all]
    by_cases q : i = 4
    · subst i
      have p : Strict (project (grid L) 4) [0,1,2,3] := by
        intro j hj
        change 67 ≤ widthOf (project (grid L) j)
        rw [sizes h e]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        exact cost j (by omega)
      obtain ⟨hard,v⟩ := plan8 h e c true
      exact False.elim (close hub h e s m t p v)
    have := cost i q; omega
  exact g.2

end Ternary.Cedar
