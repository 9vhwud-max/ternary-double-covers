import Ternary.SpruceCarrier

/-! Organize a matching on four of five axes, keeping the orientation of each matched pair. -/
namespace Ternary.Spruce
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {L : List (Box 5)} {s i j k l : Fin 5}

structure Net (L : List (Box 5)) (s i j k l : Fin 5) : Prop where
  cov : Double L
  noPoints : C L 0=0
  hub : Xi L s=3
  blank : ∀ t, t ≠ s → Xi L t=0
  frame : Five s i j k l
  radial : ∀ t, Xij L s t=0
  ij : Xij L i j=4
  kl : Xij L k l=4
  ik : Xij L i k=0
  il : Xij L i l=0
  jk : Xij L j k=0
  jl : Xij L j l=0

theorem setup (h : Double L) (a : C L 0=0) (b : C L 1=3) (c : C L 2=8) :
    ∃ s i j k l, Net L s i j k l := by
  obtain ⟨s,hs,hb,f,hf,fx,e⟩ := matching h a b c
  have one : ∀ s : Fin 5, ∃ i, s≠i := by decide +kernel
  obtain ⟨i,si⟩ := one s
  have ij : i ≠ f i := by
    intro x; exact si ((fx i).mp x.symm).symm
  have sj : s ≠ f i := by
    intro x
    have y := hf i
    rw [← x,(fx s).mpr rfl] at y
    exact si y
  obtain ⟨k,l,g⟩ := Zinc.complete si sj ij
  have ⟨_,_,sk,sl,_,ik,il,jk,jl,kl,all⟩ := g
  have fk : f k=l := by
    rcases all (f k) with t|t|t|t|t
    · have y := hf k
      rw [t,(fx s).mpr rfl] at y
      exact (sk y).elim
    · have y := hf k
      rw [t] at y; exact (jk y).elim
    · have y := congrArg f t; rw [hf,hf] at y; exact (ik y.symm).elim
    · exact (sk ((fx k).mp t).symm).elim
    · exact t
  refine ⟨s,i,f i,k,l,h,a,hs,hb,g,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t; simp [e]
  · simp [e,Ne.symm si]
  · simp [e,Ne.symm sk,fk]
  · simp [e,Ne.symm jk]
  · simp [e,Ne.symm jl]
  · simp [e,hf,Ne.symm ik]
  · simp [e,hf,Ne.symm il]

theorem Net.flip (n : Net L s i j k l) : Net L s j i k l :=
  ⟨n.cov,n.noPoints,n.hub,n.blank,by
    have ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := n.frame
    refine ⟨sj,si,sk,sl,Ne.symm ij,jk,jl,ik,il,kl,?_⟩
    intro t; rcases all t with e|e|e|e|e <;> simp [e],
    n.radial,(Xij_symm L j i).trans n.ij,n.kl,n.jk,n.jl,n.ik,n.il⟩

theorem Net.reverse (n : Net L s i j k l) : Net L s i j l k :=
  ⟨n.cov,n.noPoints,n.hub,n.blank,by
    have ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := n.frame
    refine ⟨si,sj,sl,sk,ij,il,ik,jl,jk,Ne.symm kl,?_⟩
    intro t; rcases all t with e|e|e|e|e <;> simp [e],
    n.radial,n.ij,(Xij_symm L l k).trans n.kl,n.il,n.ik,n.jl,n.jk⟩

theorem Net.mirror (n : Net L s i j k l) : Net L s k l i j :=
  ⟨n.cov,n.noPoints,n.hub,n.blank,by
    have ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := n.frame
    refine ⟨sk,sl,si,sj,kl,Ne.symm ik,Ne.symm jk,Ne.symm il,Ne.symm jl,ij,?_⟩
    intro t; rcases all t with e|e|e|e|e <;> simp [e],
    n.radial,n.kl,n.ij,(Xij_symm L k i).trans n.ik,(Xij_symm L k j).trans n.jk,
    (Xij_symm L l i).trans n.il,(Xij_symm L l j).trans n.jl⟩

/-- Order of coordinates after cutting at i: j (mate), s, l, k. -/
def arm (L : List (Box 5)) (i j k l s : Fin 5) : Six :=
  ⟨tri L i j s,tri L i j l,tri L i j k,tri L i s l,tri L i s k,tri L i l k⟩

def old (L : List (Box 5)) (j s l k : Fin 5) : Six :=
  ⟨Xij L j s,Xij L j l,Xij L j k,Xij L s l,Xij L s k,Xij L l k⟩

theorem cut (L : List (Box 5)) (g : Five s i j l k) {p q r u : Fin 4}
    (hj : Keeps i j p) (hs : Keeps i s q) (hl : Keeps i l r) (hk : Keeps i k u) :
    Mix (old L j s l k) (arm L i j k l s)
      (edges (restrictList L i 0) p q r u)
      (edges (restrictList L i 1) p q r u)
      (edges (restrictList L i 2) p q r u) := by
  obtain ⟨si,sj,sl,sk,ij,il,ik,jl,jk,lk,_⟩ := g
  exact ⟨restrict_rib L hj hs ij (Ne.symm si) (Ne.symm sj),
    restrict_rib L hj hl ij il jl,restrict_rib L hj hk ij ik jk,
    restrict_rib L hs hl (Ne.symm si) il sl,restrict_rib L hs hk (Ne.symm si) ik sk,
    restrict_rib L hl hk il ik lk⟩

def AllLit (L : List (Box 5)) (i j k : Fin 5) : Prop :=
  ∀ p q : Fin 4, Keeps i j p → Keeps i k q → ∀ v, 0 < Xij (restrictList L i v) p q

theorem Net.central (n : Net L s i j k l) :
    valid 8 centrals (arm L s i k l j)=true ∧
    (toHub (arm L s i k l j)=true → ¬AllLit L s i k) := by
  have g : Five j s i l k := by
    have ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := n.frame
    refine ⟨Ne.symm sj,Ne.symm ij,jl,jk,si,sl,sk,il,ik,Ne.symm kl,?_⟩
    intro t; rcases all t with e|e|e|e|e <;> simp [e]
  obtain ⟨q,p,r,u,hj,hi,hl,hk,fr⟩ := Zinc.remaining g
  have z {x : Fin 5} {y : Fin 4} (hx : Keeps s x y) (ne : s ≠ x) (v : Fin 3) :
      Xi (restrictList L s v) y=0 := by
    rw [← one_eq L v ne hx]
    have b := Y_cap L s x ne v
    rw [n.blank x (Ne.symm ne),n.radial] at b
    omega
  obtain ⟨si,sj,sk,sl,_⟩ := n.frame
  have h (v : Fin 3) := minimumC (restrict_double n.cov s v) fr
    (Birch.centre_two n.cov n.noPoints n.hub v)
    (z hi si v) (z hj sj v) (z hl sl v) (z hk sk v)
  have m := cut L g hi hj hl hk
  rw [show old L i j l k=ps by
    simp [old,ps,n.ij,n.il,n.ik,n.jl,n.jk,Xij_symm L l k,n.kl]] at m
  obtain ⟨v,t⟩ := boundC m (h 0) (h 1) (h 2)
  refine ⟨v,?_⟩
  intro e lit
  have w := lit p u hi hk
  have := w 0
  have := w 1
  have := w 2
  have z0 := t e
  simp only [edges] at z0
  omega

end Ternary.Spruce
