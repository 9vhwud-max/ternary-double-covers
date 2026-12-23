import Ternary.CedarGate

/-! Join three 22-box tables using the low signature and the parity of six more entries. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

abbrev Bits := Nat × Nat × Nat × Nat × Nat × Nat

def bits (x : P4) : Bits :=
  (x.1.1.2.2%2,x.1.2.1.2%2,x.1.2.2.1%2,x.2.1.1.2%2,x.2.1.2.1%2,x.2.2.1.1%2)

def third (s x y : Bits) : Bits :=
  ((s.1+x.1+y.1)%2,
   (s.2.1+x.2.1+y.2.1)%2,
   (s.2.2.1+x.2.2.1+y.2.2.1)%2,
   (s.2.2.2.1+x.2.2.2.1+y.2.2.2.1)%2,
   (s.2.2.2.2.1+x.2.2.2.2.1+y.2.2.2.2.1)%2,
   (s.2.2.2.2.2+x.2.2.2.2.2+y.2.2.2.2.2)%2)

def kinds (k : Nat) := ((items k).map bits).eraseDups
def cellOf (k : Nat) (b : Bits) := (items k).filter (fun x => bits x == b)

theorem kinds_ok {x : P4} (h : x ∈ Aster.tables) : bits x ∈ kinds (tag x) :=
  List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x,items_ok h,rfl⟩)

theorem cell_ok {x : P4} (h : x ∈ Aster.tables) : x ∈ cellOf (tag x) (bits x) :=
  List.mem_filter.mpr ⟨items_ok h,beq_self_eq_true _⟩

variable {s : Grid} {x y z a b : P4}

theorem bits_ok (g : Row s.1 s.2 x y z) :
    third (bits (rim s).1) (bits x) (bits y) = bits z := by
  have e := g.total
  have m {a b c d e : Nat} (h : a+(b+b)=c+d+e) :
      (a%2+c%2+d%2)%2=e%2 := by omega
  simp only [massRow,add4,add,shape,Prod.mk.injEq] at e
  simp only [third,bits,rim,m e.1.1.2.2,m e.1.2.1.2,m e.1.2.2.1,m e.2.1.1.2,m e.2.1.2.1,m e.2.2.1.1]

def Prior (x y : P4) : Prop :=
  tag x ≤ tag y ∧ (tag x = tag y → pack x ≤ pack y)

theorem order (x y z : P4) :
    (Prior x y ∧ Prior y z) ∨ (Prior x z ∧ Prior z y) ∨ (Prior y x ∧ Prior x z) ∨
      (Prior y z ∧ Prior z x) ∨ (Prior z x ∧ Prior x y) ∨ (Prior z y ∧ Prior y x) := by
  unfold Prior
  omega

def continueWith (hard : Bool) (marks : List (Fin 5)) (s : Grid) (r : Nat) (x y z : P4) :=
  entry s r x y z && compatible s x y z &&
    passes hard marks s (add4 (add4 x y) z) r x y z

abbrev Witness := P4 → P4 → P4 → Bool

def triples (test : Witness) (s : Grid) (a b c : Nat) :=
  (kinds a).any fun i => (kinds b).any fun j =>
    let k := third (bits s.1) i j
    let t := cellOf c k
    !t.isEmpty &&
    (cellOf a i).any fun x => (cellOf b j).any fun y =>
      decide (a=b → pack x ≤ pack y) &&
      t.any fun z =>
        decide (b=c → pack y ≤ pack z) && test x y z

def trial (s : Grid) (test : Witness) :=
  let v := (choices (add4 s.1 s.2)).map stamp
  let t := tag (aggregate s)
  v.any fun a => v.any fun b =>
    decide (a ≤ b ∧ a+2*b ≤ t) &&
      (let c := t-(a+b)
       v.contains c && triples test s a b c)

theorem trial_ok (h : Actual s) (w : widthOf s = 66) :
    ∃ x y z, Row s.1 s.2 x y z ∧ ∀ test : Witness,
      test x y z = true → trial (rim s) test = true := by
  have branch {x y z : P4} (g : Row s.1 s.2 x y z)
      (p : Prior x y) (q : Prior y z) :
      ∃ x y z, Row s.1 s.2 x y z ∧ ∀ test : Witness,
        test x y z = true → trial (rim s) test = true := by
    refine ⟨x,y,z,g,fun test hit => ?_⟩
    have total : tag (aggregate (rim s)) = tag x+tag y+tag z := by
      change tag (massRow s.1 s.2) = _
      rw [g.total,tag_add,tag_add]
    have v := g.weight
    have := g.p.floor
    have := g.q.floor
    have := g.r.floor
    unfold widthOf at w
    have ax := g.p.near (by omega)
    have ay := g.q.near (by omega)
    have az := g.r.near (by omega)
    have listed {u} (a : u ∈ Aster.tables) (b : fits4 u (add4 s.1 s.2) = true) :
        tag u ∈ (choices (add4 (rim s).1 (rim s).2)).map stamp := by
      have b' : low4 u ∈ choices (add4 (rim s).1 (rim s).2) := by
        have q0 := choices_ok a b
        exact q0
      exact List.mem_map.mpr ⟨low4 u,b',rfl⟩
    have le : tag x ≤ tag y ∧ tag x + 2*tag y ≤ tag (aggregate (rim s)) := by
      have := p.1
      have := q.1
      omega
    refine List.any_eq_true.mpr ⟨_,listed ax g.px,List.any_eq_true.mpr
      ⟨_,listed ay g.py,?_⟩⟩
    have e : tag (aggregate (rim s)) - (tag x + tag y) = tag z := by omega
    simp only [decide_eq_true le,e,Bool.true_and]
    rw [List.contains_iff_mem.mpr (listed az g.pz),Bool.true_and]
    refine List.any_eq_true.mpr ⟨_,kinds_ok ax,List.any_eq_true.mpr ⟨_,kinds_ok ay,?_⟩⟩
    simp only [bits_ok g]
    have nt : (cellOf (tag z) (bits z)).isEmpty = false := by
      have k := cell_ok az
      cases eq : cellOf (tag z) (bits z)
      · rw [eq] at k; contradiction
      rfl
    simp only [nt,Bool.not_false,Bool.true_and]
    refine List.any_eq_true.mpr ⟨_,cell_ok ax,List.any_eq_true.mpr ⟨_,cell_ok ay,?_⟩⟩
    rw [decide_eq_true p.2,Bool.true_and]
    refine List.any_eq_true.mpr ⟨_,cell_ok az,?_⟩
    rw [decide_eq_true q.2,Bool.true_and,hit]
  have a : Present s.1 s.2 := h.face 4
  obtain ⟨x,y,z,g⟩ := a
  rcases order x y z with t|t|t|t|t|t
  · exact branch g t.1 t.2
  · exact branch g.back t.1 t.2
  · exact branch g.flip t.1 t.2
  · exact branch g.flip.back t.1 t.2
  · exact branch g.back.flip t.1 t.2
  · exact branch g.flip.back.flip t.1 t.2

theorem continue_ok (h : Actual s) {marks} (u : Strict s marks) (hard : Bool)
    (g : Row s.1 s.2 x y z) :
    continueWith hard marks (rim s) (charge4 s) x y z = true := by
  rw [continueWith,entry_ok g,compatible_ok g,← g.total,Bool.true_and,Bool.true_and]
  exact passes_ok hard h u g

end Ternary.Cedar
