import Ternary.CedarTriple

/-! A parameterized family of exact checks. Partitioning a finite search by a residue never assumes that the residue determines the input. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

abbrev Plan := List (Nat × Nat × Bool)

def tests (q : Edges) (i : Fin 5) (m : List (Fin 5)) (v : Plan) (x y z : P4) :=
  v.any fun a => continueWith a.2.2 m (project (seed a.1 q) i) a.2.1 x y z

def shard (n : Nat) (x y z : P4) := ((pack x + pack y + pack z) % 1009) % n

def run (q : Edges) (i : Fin 5) (m : List (Fin 5)) (v : Plan) (n k : Nat) :=
  trial (project (seed 0 q) i) (fun x y z =>
    decide (shard n x y z = k) && tests q i m v x y z)

def Blocked (q : Edges) (i : Fin 5) (m : List (Fin 5)) (v : Plan) : Prop :=
  ∃ n : Nat, 0 < n ∧ ∀ k, k < n → run q i m v n k = false

private theorem same (z : Nat) (q : Edges) (i : Fin 5) (test : Witness) :
    trial (project (seed z q) i) test = trial (project (seed 0 q) i) test := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := q
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl

variable {L : List (Box 5)} {q : Edges} {i : Fin 5} {m : List (Fin 5)} {v : Plan}

theorem close (block : Blocked q i m v) (h : Double L) (e : Exceptional L) (s : Xi L 4 = 3)
    (g : low L = q) (o : Birch.size L i = 66) (p : Strict (project (grid L) i) m)
    {hard} (a : (C L 5,C L 4,hard) ∈ v) : False := by
  obtain ⟨n,hn,none⟩ := block
  obtain ⟨u,l⟩ := projected h e i
  obtain ⟨x,y,z,r,j⟩ := trial_ok u ((sizes h e i).trans o)
  have b := continue_ok u p hard r
  have rim0 : rim (project (grid L) i) = project (seed (C L 5) q) i := by
    rw [project_rim,seed_eq e s,g]
  have top : charge4 (project (grid L) i) = C L 4 :=
    congrArg (fun x => x.2.2.2.2.1) (l.trans (levels_eq L))
  rw [rim0,top] at b
  have ht : tests q i m v x y z = true := List.any_eq_true.mpr ⟨_,a,b⟩
  have u' := j (fun a b c => decide (shard n a b c = shard n x y z) && tests q i m v a b c)
    (by rw [ht]; simp)
  rw [rim0,same] at u'
  have no := none (shard n x y z) (Nat.mod_lt _ hn)
  unfold run at no
  rw [no] at u'
  contradiction

theorem strict_nil (w : Grid) : Strict w [] := by simp [Strict]

def pairs8 : Edges := (0,0,4,0,4,0,0,0,0,0)

def eight (hard : Bool) : Plan := [(5,11,false),(6,8,hard),(7,5,false)]
def ten : Plan := [(5,12,false),(6,9,false)]

theorem plan8 (h : Double L) (e : Exceptional L) (c : C L 2 = 8) (b : Bool) :
    ∃ hard, (C L 5,C L 4,hard) ∈ eight b := by
  have := size5 L
  have := vol5 h
  unfold Exceptional at e
  simp only [eight,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rcases (show C L 3 = 14 ∨ C L 3 = 16 ∨ C L 3 = 18 by omega) with p|p|p
  · exact ⟨false,.inl ⟨by omega,by omega,rfl⟩⟩
  · exact ⟨b,.inr (.inl ⟨by omega,by omega,rfl⟩)⟩
  · exact ⟨false,.inr (.inr ⟨by omega,by omega,rfl⟩)⟩

theorem plan10 (h : Double L) (e : Exceptional L) (c : C L 2 = 10) :
    (C L 5,C L 4,false) ∈ ten := by
  have := size5 L
  have := vol5 h
  unfold Exceptional at e
  simp only [ten,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,and_true]
  omega

end Ternary.Cedar
