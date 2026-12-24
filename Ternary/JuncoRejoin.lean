import Ternary.JuncoRigid

/-! Rejoining an axis to a complete section: two substantial alternate classes force a clique. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}

theorem Shape.varies (s : Shape I L) (hi : i ∈ I) (a : Z) :
    ∃ x ∈ L, x i ≠ a := by
  have p := (s.small hi a).2
  have f := len_cut L i a
  have e : cut L i a ≠ [] := by intro z;rw [z] at f;simp at f;omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ e
  exact ⟨x,mem_cut.mp hx⟩

theorem Closed.anchor (cl : Closed I L) (d : I.Nodup) (hj : j ∈ I)
    (r : Complete (I.erase j) (cut L j a)) (hk : k ∈ I) (kj : k ≠ j)
    (p : Cross L j k b c) (hl : l ∈ I.erase j) : ∃ t, Cross L j l b t := by
  by_cases lk : l = k
  · subst l;exact ⟨c,p⟩
  have edge := (r k (erase_in kj hk) l hl lk).lift
  have no : ¬Edge L j l := fun z =>
    p.notEdge (cl (List.mem_of_mem_erase hl) hj hk (erase_ne d hl) lk kj.symm z.symm edge.symm)
  obtain ⟨u,v,q⟩ := crossed no
  have y := edge.center p.symm q.symm
  subst u;exact ⟨v,q⟩

theorem rejoin (g : Good I L) (h : Valid I L) (d : I.Nodup) (hj : j ∈ I)
    (s : Shape (I.erase j) (cut L j a))
    (bc : b ≠ c) (u : 2 ≤ size L j b) (v : 2 ≤ size L j c) : Shape I L := by
  have e := List.length_erase_of_mem hj
  have n : 3 ≤ (I.erase j).length := by
    rcases s with q|q
    · exact q.1
    · rw [q.1];decide
  apply g.2 j hj (by omega)
  intro k hk kj
  apply Classical.byContradiction;intro z
  obtain ⟨p,q,w⟩ := crossed z
  have all (l) := g.1.anchor (l:=l) d hj s.complete hk kj w
  obtain ⟨x,hx,r⟩ := s.varies (erase_in kj hk) q
  have xl := (mem_cut.mp hx).1
  have xj := w.symm.only xl r
  have one (t) (tp : t ≠ p) : size L j t ≤ 1 := by
    refine thin h d hj ⟨x,xl,by rw [xj];exact tp.symm⟩ ?_
    intro l hl
    obtain ⟨y,m⟩ := all l hl
    exact ⟨y,fun u hu eq => m.only hu (by rw [eq];exact tp)⟩
  by_cases bp : b = p
  · have := one c (by rw [←bp];exact bc.symm);omega
  · have := one b bp;omega

theorem keep_size (L : Fam) (j : Nat) (ab : a ≠ b) :
    size (cut L j a) j b = size L j b := by
  rw [size,part_cut,size]
  have u : cut (part L j b) j a = part L j b := by
    apply List.filter_eq_self.mpr
    intro x hx;simp [(mem_part.mp hx).2,ab.symm]
  rw [u]

theorem cutsum (L : Fam) (j : Nat) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    size L j b + size L j c = (cut L j a).length := by
  have p := len3 L j
  rw [sum_order ab ac bc] at p
  have := len_cut L j a;omega

theorem size_drop (L : Fam) (i j : Nat) (a b : Z) :
    size (part L i a) j b + size (cut L i a) j b = size L j b := by
  have t := len_cut (part L j b) i a
  rw [size,size,part_cut]
  have eq : part (part L i a) j b = part (part L j b) i a := by
    simp only [part,List.filter_filter,Bool.and_comm]
  rw [eq]
  exact t

end Ternary.Junco
