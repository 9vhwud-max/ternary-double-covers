import Ternary.CedarFinish

/-! A stratified joint test at the first width-66 axis. The residue only partitions the witness search. -/
namespace Ternary.Larch
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

def group (n : Nat) (x : P4) := pack x % 1009 % n

def blocks (n k : Nat) (test : Witness) (s : Grid) (a b c : Nat) :=
  (kinds a).any fun i => (kinds b).any fun j =>
    let r := third (bits s.1) i j
    let t := cellOf c r
    !t.isEmpty &&
    (cellOf a i).any fun x =>
      decide (group n x = k) &&
      (cellOf b j).any fun y =>
        decide (a=b → pack x ≤ pack y) &&
        t.any fun z =>
          decide (b=c → pack y ≤ pack z) && test x y z

def sample (n k : Nat) (s : Grid) (test : Witness) :=
  let v := (choices (add4 s.1 s.2)).map stamp
  let t := tag (aggregate s)
  v.any fun a => v.any fun b =>
    decide (a ≤ b ∧ a+2*b ≤ t) &&
      (let c := t-(a+b)
       v.contains c && blocks n k test s a b c)

theorem sample_ok {n k} {s : Grid} {test : Witness}
    (p : trial s (fun x y z => decide (group n x = k) && test x y z) = true) :
    sample n k s test = true := by
  simp only [trial,triples,sample,blocks,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at p ⊢
  obtain ⟨a,ha,b,hb,hc,hd,i,hi,j,hj,ht,x,hx,y,hy,o,z,hz,u,g,v⟩ := p
  exact ⟨a,ha,b,hb,hc,hd,i,hi,j,hj,ht,x,hx,g,y,hy,o,z,hz,u,v⟩

def run10 (q : Edges) (i : Fin 5) (m : List (Fin 5)) (n k : Nat) :=
  sample n k (project (seed 0 q) i) (tests q i m ten)

def Forbid (q : Edges) (i : Fin 5) (m : List (Fin 5)) : Prop :=
  ∃ n : Nat, 0 < n ∧ ∀ k, k < n → run10 q i m n k = false

variable {L : List (Box 5)} {q : Edges} {i : Fin 5} {m : List (Fin 5)}

private theorem lowTrial (z : Nat) (q : Edges) (i : Fin 5) (test : Witness) :
    trial (project (seed z q) i) test = trial (project (seed 0 q) i) test := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := q
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem stop (f : Forbid q i m) (h : Double L) (e : Exceptional L) (s : Xi L 4 = 3)
    (g : low L = q) (o : Birch.size L i = 66) (p : Strict (project (grid L) i) m)
    (c : C L 2 = 10) : False := by
  obtain ⟨n,hn,none⟩ := f
  obtain ⟨u,l⟩ := projected h e i
  obtain ⟨x,y,z,r,j⟩ := trial_ok u ((sizes h e i).trans o)
  have b := continue_ok u p false r
  have rim0 : rim (project (grid L) i) = project (seed (C L 5) q) i := by
    rw [project_rim,seed_eq e s,g]
  have top : charge4 (project (grid L) i) = C L 4 :=
    congrArg (fun x => x.2.2.2.2.1) (l.trans (levels_eq L))
  rw [rim0,top] at b
  have ht : tests q i m ten x y z = true := List.any_eq_true.mpr ⟨_,plan10 h e c,b⟩
  have u' := j (fun a b c => decide (group n a = group n x) && tests q i m ten a b c)
    (by rw [ht]; simp)
  rw [rim0,lowTrial] at u'
  have no := none (group n x) (Nat.mod_lt _ hn)
  have hit : run10 q i m n (group n x) = true := sample_ok u'
  rw [no] at hit
  contradiction

end Ternary.Larch
