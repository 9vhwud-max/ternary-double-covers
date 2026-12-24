import Ternary.JuncoShape

/-! A surviving two-word colour class certifies all edges at its pivot. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}

theorem only_one (h : Valid I [x]) : False := by
  obtain ⟨w,u,_⟩ := common I x x
  have := h w;simp [freq,u] at this

theorem only_two (h : Valid I [x,y]) (d : I.Nodup) (hi : i ∈ I) : x i = y i := by
  apply Classical.byContradiction; intro ne
  have v := h.slice d hi (y i)
  simp [cut,ne] at v
  exact only_one v

theorem list_two (len : L.length = 2) : ∃ x y : W, L = [x,y] := by
  cases L with
  | nil => simp at len
  | cons x r =>
    cases r with
    | nil => simp at len
    | cons y r =>
      have z : r = [] := by simpa using len
      exact ⟨x,y,by rw [z]⟩

def PairAt (I : Ax) (L : Fam) (i : Nat) (a : Z) :=
  ∃ x y, part L i a = [x,y] ∧ ∀ k ∈ I, k ≠ i → x k ≠ y k

theorem Star.pair (e : Star I L i) (h : Valid I L) (d : I.Nodup)
    (hi : i ∈ I) (p : size L i a = 2) : PairAt I L i a := by
  obtain ⟨x,y,r⟩ := list_two p
  refine ⟨x,y,r,?_⟩
  intro k hk ki eq
  obtain ⟨w,hw,wi,wk⟩ := (e k hk ki).varies h d hi hk ki.symm a (x k)
  have g := (mem_part (i:=i) (a:=a)).mpr ⟨hw,wi⟩
  rw [r] at g
  rcases List.mem_cons.mp g with rfl|u
  · exact wk rfl
  · exact wk ((congrArg (fun f : W => f k) (List.mem_singleton.mp u)).trans eq.symm)

theorem PairAt.size_eq (p : PairAt I L i a) : size L i a = 2 := by
  obtain ⟨_,_,g,_⟩ := p;rw [size,g];rfl

theorem PairAt.star (p : PairAt I L i a) (h : Valid I L) (d : I.Nodup)
    (n : 3 ≤ I.length) (_hi : i ∈ I) : Star I L i := by
  obtain ⟨x,y,w,g⟩ := p
  intro k hk ki
  apply Classical.byContradiction;intro z
  obtain ⟨u,v,r⟩ := crossed z
  have xv := mem_part.mp (show x ∈ part L i a by rw [w];simp)
  have yv := mem_part.mp (show y ∈ part L i a by rw [w];simp)
  have eq : a = u := by
    apply Classical.byContradiction;intro au
    exact g k hk ki ((r.only xv.1 (by rw [xv.2];exact au)).trans
      (r.only yv.1 (by rw [yv.2];exact au)).symm)
  subst u
  have sub : part (cut L k v) i a = cut L k v := by
    apply List.filter_eq_self.mpr
    intro b hb;obtain ⟨l,t⟩ := mem_cut.mp hb
    exact beq_iff_eq.mpr (r.symm.only l t)
  have val := h.slice d hk v
  rw [←sub,part_cut,w] at val
  by_cases xx : x k = v
  · have yy : y k ≠ v := by rw [←xx];exact (g k hk ki).symm
    simp [cut,xx,yy] at val
    exact only_one val
  by_cases yy : y k = v
  · simp [cut,xx,yy] at val
    exact only_one val
  simp [cut,xx,yy] at val
  obtain ⟨l,hl,no⟩ := beyond d [i,k] (by simp;omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
  exact g l hl no.1 (only_two val (d.erase _) (erase_in no.2 hl))

theorem PairAt.retain (p : PairAt I L i a) (hk : k ∈ I) (ki : k ≠ i) :
    ∃ t, PairAt (I.erase k) (cut L k t) i a ∧
      ∀ u, u ≠ t → size (cut L k u) i a = 1 := by
  obtain ⟨x,y,w,g⟩ := p
  have r := g k hk ki
  obtain ⟨t,tx,ty⟩ := third (x k) (y k)
  refine ⟨t,⟨x,y,?_,fun l hl => g l (List.mem_of_mem_erase hl)⟩,?_⟩
  · rw [part_cut,w];simp [cut,tx.symm,ty.symm]
  intro u ne
  rw [size,part_cut,w]
  rcases (exhaust tx ty r u).resolve_left ne with e|e <;>
    rw [e] <;> simp [cut,r,r.symm]

end Ternary.Junco
