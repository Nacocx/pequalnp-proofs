import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123138.Source.Model
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
theorem getRep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (getRep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (getRep w i) (getRep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (getRep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

theorem extractPlan {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

theorem bRead (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [bRead]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

theorem exeBits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 512
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def inputs : List Sig := [(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 8938538619 1000000000000000000) 961731399716016665) 1000000000000000000) 470564084986243880) 1000000000000000000) 394928918482374295) 1000000000000000000) 814509353382364651) 1000000000000000000) 201249532111268951) 1000000000000000000) 793354572124324033) 1000000000000000000) 902502588541297713) 1000000000000000000) 297622432670722730)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 10726246343 1000000000000000000) 954077679659219998) 1000000000000000000) 564676901983492656) 1000000000000000000) 473914702178849154) 1000000000000000000) 977411224058837581) 1000000000000000000) 441499438533522742) 1000000000000000000) 152025486549188840) 1000000000000000000) 683003106249557255) 1000000000000000000) 957146919204867276)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 12619113345 1000000000000000000) 828326681952023527) 1000000000000000000) 723149296451167831) 1000000000000000000) 145782002563351947) 1000000000000000000) 32248498892750095) 1000000000000000000) 813528751215909108) 1000000000000000000) 414147631234339812) 1000000000000000000) 568238948528890889) 1000000000000000000) 361349316711608560)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13355637471 1000000000000000000) 71225126423931515) 1000000000000000000) 722554897411352724) 1000000000000000000) 14212858744092333) 1000000000000000000) 45803858750303603) 1000000000000000000) 351283347590378511) 1000000000000000000) 628981150567083381) 1000000000000000000) 395178964979993470) 1000000000000000000) 452478654262869760)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13407603346 1000000000000000000) 151304507647333602) 1000000000000000000) 124270744930157291) 1000000000000000000) 580986197148043437) 1000000000000000000) 687863763597662002) 1000000000000000000) 711256755796972443) 1000000000000000000) 613438635551055889) 1000000000000000000) 478487182262900810) 1000000000000000000) 351549134401372160)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13407807926 1000000000000000000) 820848549984871490) 1000000000000000000) 950625460264621687) 1000000000000000000) 587329935306297008) 1000000000000000000) 442977448960781863) 1000000000000000000) 686381587396241115) 1000000000000000000) 434734742314166555) 1000000000000000000) 940848600484775015) 1000000000000000000) 44616064818216960)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13407807929 1000000000000000000) 942597098847186273) 1000000000000000000) 910239236969444018) 1000000000000000000) 900783322580063136) 1000000000000000000) 98668673514857287) 1000000000000000000) 274768220802268387) 1000000000000000000) 129003177701362428) 1000000000000000000) 774192761570871467) 1000000000000000000) 260109520434626560)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13407807929 1000000000000000000) 942597099574024998) 1000000000000000000) 205846127439963814) 1000000000000000000) 395998898511282403) 1000000000000000000) 621620416268583029) 1000000000000000000) 620646167694378705) 1000000000000000000) 270794824322841769) 1000000000000000000) 944638336182637648) 1000000000000000000) 515027502377205760)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13407807929 1000000000000000000) 942597099574024998) 1000000000000000000) 205846127479365820) 1000000000000000000) 592393377723561443) 1000000000000000000) 721764030073431184) 1000000000000000000) 712636981971479856) 1000000000000000000) 705023170278632780) 1000000000000000000) 869088242247907112) 1000000000000000000) 362425735876444160))]
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)

theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none

theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

def poolCut (u : Bool) (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB u d pool)

theorem poolCut_sound {u raw T d L} (slice : Slice u raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool u d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut u d L cap cs.length pool ws = true) :
    Impossible u T cap ws.toFinset := by
  intro k hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply u bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega

abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]

theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp

theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _

theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl

def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))

theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩

theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL

theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩

def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)

theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)

theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩

def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True

theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩

theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)

def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)

theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1

def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he

abbrev Bits := BitVec 152
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 152 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 152 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 152 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 152 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)

theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]

def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def asRow (cols : Nat → Bits) (i : Fin 152) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨hv,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)

def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb

theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha

theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))

theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩

def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693951
  ((n*n % 2305843009213693951)*(n+7)+971*n) % 2305843009213693951
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok

abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b

theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]

def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 152 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h

def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]
def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (opsOf ctx.2.2.2.1.2).all (testPair ctx a b))
def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs

theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (opsOf_mem hd)
      · exact ih h.2 haTail hbTail

theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto

theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)

theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]

def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run

def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)

def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws
theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)

end PEqualNP.Outside.L_meta_123138.Source.Model

namespace PEqualNP.Outside.L_meta_123138.Source
open PEqualNP.Outside.L_meta_123138.Source.Model
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Atlas := Nat × List Decor × Sig × (Nat → Nat) × (Nat → Nat → Nat) ×
  (Nat → Nat → Nat) × (Nat → Nat → Nat) × List BoundPool

def top (g : Atlas) := g.1
def first (g : Atlas) := g.2.1
def target (g : Atlas) := g.2.2.1
def count (g : Atlas) := g.2.2.2.1
def record (g : Atlas) := g.2.2.2.2.1
def tip (g : Atlas) := g.2.2.2.2.2.1
def locate (g : Atlas) := g.2.2.2.2.2.2.1
def apools (g : Atlas) := g.2.2.2.2.2.2.2
def items (g : Atlas) (k i : Nat) : List Decor :=
  let d := top g-k
  let v := record g k i
  selectLive (v >>> (10*d)) (decodeBank d v (first g))
def vals (g : Atlas) (k i : Nat) := (items g k i).map Prod.fst
def roots (g : Atlas) := (first g).map Prod.fst

def SBf (j : Nat) : Nat := [6, 6, 8, 4, 6, 6].getD j 0

def tips (raw : List Sig) (v : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let b := v % 256
    (b/36,raw.getD (b/6 % 6) zero,raw.getD (b % 6) zero)::tips raw (v >>> 8) n

def deadTest (raw : List Sig) (ws : List Sig) (k hint : Nat) : Bool :=
  let j := min ((hint % 8)-1) 5
  let d := neg (raw.getD j zero)
  let cs := tips raw (hint >>> 6) (hint/8 % 8)
  (makePool true d raw cs).any (fun pool => poolCut true d (SBf j) k cs.length pool ws)

def mirrorSteps : List Move := []

def variant (g : Atlas) (code : Nat) (ws : List Sig) : List Sig :=
  if code % 2 == 1 && autoOK (target g) mirrorSteps then ws.map (movedWord mirrorSteps.reverse) else ws

theorem variant_ok {g k ws} (h : Impossible true (target g) k (List.toFinset ws)) (code : Nat) :
    Impossible true (target g) k (variant g code ws).toFinset := by
  unfold variant
  split
  next e =>
    simp only [Bool.and_eq_true] at e
    exact rotate_excluded h _ e.2
  next => exact h

def links (g : Atlas) (k tag : Nat) : List (List Sig) :=
  let code := locate g k tag
  let row := code / 2
  if row < count g k then [variant g code (vals g k row)] else []

def checkRow (g : Atlas) (k i : Nat) : Bool :=
  let ws := items g k i
  let vs := ws.map Prod.fst
  let h := tip g k i
  decide vs.Nodup && !vs.contains (target g) &&
    (if h != 0 then deadTest (roots g) vs k h else
      testAll (k,ws.length,ws,preCov true ws,apools g,links g (k-1)) ws)

def Ready (g : Atlas) (r s : Fin 152 → Row) :=
  properPairs (target g) r s ∧ (∀ p ∈ apools g, ValidPool true (roots g) (target g) p) ∧
    (∀ a ∈ first g, faithful r s a) ∧
    ∀ k i, i < count g k → tip g k i ≠ 0 →
      Slice true (roots g) (target g) (neg ((roots g).getD (min ((tip g k i % 8)-1) 5) zero)) (SBf (min ((tip g k i % 8)-1) 5))

theorem checked {g : Atlas} {r s} (ready : Ready g r s) (k : Nat)
    (good : ∀ l ≤ k, ∀ i < count g l, checkRow g l i = true) :
    ∀ i < count g k, Impossible true (target g) k (vals g k i).toFinset := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hi
    have h := good k (by omega) i hi
    simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not] at h
    by_cases hn : tip g k i = 0
    · simp only [hn,bne_self_eq_false, Bool.false_eq_true,ite_false] at h
      by_cases hk : k=0
      · subst k
        intro n cap run
        have : n=0 := by omega
        subst n
        have hm : target g ∈ (vals g 0 i).toFinset := run.1 ▸ Finset.mem_singleton_self _
        exact h.1.2 (List.mem_toFinset.mp hm)
      apply node_sound (raw:=roots g) ready.1 _ h.1.1 h.1.2 _ _ h.2
      · intro a ha
        exact decode_faithful _ _ _ _ _ ready.2.2.1 _ ((selectLive_sub _ _).subset ha)
      · exact ready.2.1
      · intro tag xs hx
        simp only [links] at hx
        split at hx
        next le =>
          obtain rfl := List.mem_singleton.mp hx
          exact variant_ok (ih (k-1) (by omega) (fun l hl => good l (by omega)) _ le) _
        next => simp at hx
    · simp only [bne_iff_ne.mpr hn, ite_true] at h
      have test := h.2
      simp only [deadTest,Option.any_eq_true] at test
      obtain ⟨bank,he,hc⟩ := test
      exact poolCut_sound (ready.2.2.2 k i hi hn) _ he h.1.1 hc

def segment (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => test (start+n) && segment test start n

theorem segmentRange {test start n} (h : segment test start n=true) (i : Nat)
    (lo : start ≤ i) (hi : i<start+n) : test i=true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ n ih =>
    simp only [segment,Bool.and_eq_true] at h
    by_cases eq : i=start+n
    · exact eq.symm ▸ h.1
    · exact ih h.2 (lt_of_le_of_ne (Nat.le_of_lt_succ hi) eq)

def blockOK (g : Atlas) (k start n : Nat) := segment (checkRow g k) start n

theorem block_range {g k a n} (h : blockOK g k a n=true) (i : Nat)
    (lo : a ≤ i) (hi : i<a+n) : checkRow g k i=true := segmentRange h i lo hi

def Interval (g : Atlas) (k start n : Nat) := ∀ i : Nat, start ≤ i → i < start+n → checkRow g k i=true
theorem concat {g k a m n} (x : Interval g k a m) (y : Interval g k (a+m) n) :
    Interval g k a (m+n) := by
  intro i lo hi
  by_cases mid : i<a+m
  · exact x i lo mid
  · exact y i (Nat.le_of_not_gt mid) (Nat.add_assoc a m n ▸ hi)

end PEqualNP.Outside.L_meta_123138.Source

namespace PEqualNP.Outside.L_meta_123138.Source
open PEqualNP.Outside.L_meta_123138.Source.Model
def s0K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s0K4 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 238995324 1000000000000000000) 520694440810927668) 1000000000000000000) 292268698490980030) 1000000000000000000) 741246161920385240) 1000000000000000000) 62946955725167664))
  | _ => 0
def s0K3 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul 2140141 1000000000000000000) 127619375564916001))
  | _ => 0
def s0N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 14
  | 3 => 3
  | _ => 0
def s0R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt s0K5 (i*5) 5
  | 4 => packedAt s0K4 (i*16) 16
  | 3 => packedAt s0K3 (i*27) 27
  | _ => 0
def s0I (k h : Nat) : Nat :=
  match k with
  | 5 => 2*((h/1+packedAt s0K5 (5+(h % 1)*1) 1) % 1)
  | 4 => 2*((h/11+packedAt s0K4 (224+(h % 11)*4) 4) % 14)
  | 3 => 2*((h/1+packedAt s0K3 (81+(h % 1)*2) 2) % 3)
  | _ => 0
def s0Pos : Nat → Bits
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5708990770 1000000000000000000) 823839524233143877) 1000000000000000000) 797980545530986495))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 88511526 1000000000000000000) 859683720330710532) 1000000000000000000) 782891706412994111))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 89197557 1000000000000000000) 542606666999441970) 1000000000000000000) 848142571257000908))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5619787811 1000000000000000000) 297359893932738994) 1000000000000000000) 286188733797434352))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5708990749 1000000000000000000) 556191591983974921) 1000000000000000000) 157286749867604992))
  | _ => 0
def s0Neg : Nat → Bits
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 179124850 1000000000000000000) 800291053315466102) 1000000000000000000) 544680572743267541))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 1813778950 1000000000000000000) 432190596207861986) 1000000000000000000) 14690497798900266))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 3799895902 1000000000000000000) 15706148631960833) 1000000000000000000) 675832571070567244))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 1143505810 1000000000000000000) 577475562112479030) 1000000000000000000) 906780628369081264))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 4360410255 1000000000000000000) 33578601666322410) 1000000000000000000) 567919015747841024))
  | _ => 0
def s0Atlas : Atlas := ⟨5,rawDecor 62 s0Pos s0Neg, (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 10726246306 1000000000000000000) 492521225065062249) 1000000000000000000) 584916159892020633) 1000000000000000000) 28769032747910512) 1000000000000000000) 27058404717496540) 1000000000000000000) 242621379188575888) 1000000000000000000) 725283400408448633) 1000000000000000000) 261157224972115532) 1000000000000000000) 155932259676897472)), s0N, s0R, (fun _ _ => 0), s0I, []⟩
end PEqualNP.Outside.L_meta_123138.Source
namespace PEqualNP.Outside.L_meta_123138.Source
open PEqualNP.Outside.L_meta_123138.Source.Model
def s1K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s1K4 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 61139149 1000000000000000000) 56210928405169689) 1000000000000000000) 155497457788051779) 1000000000000000000) 62987701673121115) 1000000000000000000) 866837143889440288))
  | _ => 0
def s1K3 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul 1913762 1000000000000000000) 973140135913506081))
  | _ => 0
def s1N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 14
  | 3 => 3
  | _ => 0
def s1R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt s1K5 (i*5) 5
  | 4 => packedAt s1K4 (i*16) 16
  | 3 => packedAt s1K3 (i*27) 27
  | _ => 0
def s1I (k h : Nat) : Nat :=
  match k with
  | 5 => 2*((h/1+packedAt s1K5 (5+(h % 1)*1) 1) % 1)
  | 4 => 2*((h/11+packedAt s1K4 (224+(h % 11)*4) 4) % 14)
  | 3 => 2*((h/1+packedAt s1K3 (81+(h % 1)*2) 2) % 3)
  | _ => 0
def s1Pos : Nat → Bits
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5708990770 1000000000000000000) 823839524233143877) 1000000000000000000) 797980545530986495))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 88511526 1000000000000000000) 859683720330710532) 1000000000000000000) 782891706412994111))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 89197557 1000000000000000000) 542606666999441970) 1000000000000000000) 848142571257000908))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5619787811 1000000000000000000) 297359893932738994) 1000000000000000000) 286188733797434352))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5708990749 1000000000000000000) 556191591983974921) 1000000000000000000) 157286749867604992))
  | _ => 0
def s1Neg : Nat → Bits
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 179124850 1000000000000000000) 800291053315466102) 1000000000000000000) 544680572743267541))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 1813778950 1000000000000000000) 432190596207861986) 1000000000000000000) 14690497798900266))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 3799895902 1000000000000000000) 15706148631960833) 1000000000000000000) 675832571070567244))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 1143505810 1000000000000000000) 577475562112479030) 1000000000000000000) 906780628369081264))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 4360410255 1000000000000000000) 33578601666322410) 1000000000000000000) 567919015747841024))
  | _ => 0
def s1Atlas : Atlas := ⟨5,rawDecor 61 s1Pos s1Neg, (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 8938538588 1000000000000000000) 743767687554218541) 1000000000000000000) 320763466576683860) 1000000000000000000) 857307527289925426) 1000000000000000000) 689215337264580450) 1000000000000000000) 202184482657146573) 1000000000000000000) 937736167007040527) 1000000000000000000) 717631020810096276) 1000000000000000000) 796610216397414560)), s1N, s1R, (fun _ _ => 0), s1I, []⟩
end PEqualNP.Outside.L_meta_123138.Source
namespace PEqualNP.Outside.L_meta_123138.Source
open PEqualNP.Outside.L_meta_123138.Source.Model
def s2K7 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s2K6 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 860160 1000000000000000000) 800275708271452956) 1000000000000000000) 996888419390160105) 1000000000000000000) 960188096942282252) 1000000000000000000) 923709259806915454) 1000000000000000000) 340896898481613406) 1000000000000000000) 178297205017053130) 1000000000000000000) 808275662551884230) 1000000000000000000) 205851525944715518) 1000000000000000000) 667138094345425408) 1000000000000000000) 605963313855356233) 1000000000000000000) 89270424699413223) 1000000000000000000) 554028831706003750) 1000000000000000000) 357356388205788482))
  | _ => 0
def s2K5 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3898070296 32) 3405687064) 64) (Nat.add (Nat.shiftLeft 2921964055 31) 1652704250)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2164809684 32) 3256611484) 63) (Nat.add (Nat.shiftLeft 1132352204 31) 400903303))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3127122271 32) 1411661298) 64) 901140290167825969) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2381926465 32) 4253557271) 64) (Nat.add (Nat.shiftLeft 3309863658 32) 2735759189)))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2289019481 32) 2381662785) 64) (Nat.add (Nat.shiftLeft 4254090263 32) 3576201978)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2769346516 32) 3255560846) 63) (Nat.add (Nat.shiftLeft 1702711308 31) 1473592451))) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3968043102 32) 336800738) 64) (Nat.add (Nat.shiftLeft 2588114512 32) 2351934089)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2112246165 31) 2023924059) 61) 185247361134771914)))) 1024) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2250199828 32) 1123853081) 64) (Nat.add (Nat.shiftLeft 3198805047 31) 1923113342)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2820693908 32) 51112612) 63) (Nat.add (Nat.shiftLeft 1701794372 31) 401949899))) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4133490783 32) 1409556337) 64) 162680790007663186) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1603588619 30) 1050845263) 61) (Nat.add (Nat.shiftLeft 1250006481 30) 290238410)))) 511) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3292254848 32) 1668108816) 64) (Nat.add (Nat.shiftLeft 4284616837 32) 4048695804)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2281840498 32) 411499176) 63) 593285795280406594)) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4195935287 32) 3309340414) 64) (Nat.add (Nat.shiftLeft 2762006356 32) 3256613522)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2172538892 32) 2949280279) 63) (Nat.add (Nat.shiftLeft 2093626046 31) 1427246074)))))) 2048) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2592309076 32) 138249249) 64) 430454686616135223) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3578544892 32) 2719014804) 64) (Nat.add (Nat.shiftLeft 2285356360 31) 1702645836))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3079172631 32) 2098082556) 64) (Nat.add (Nat.shiftLeft 2819111908 32) 352777888)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2575158338 32) 466255971) 64) (Nat.add (Nat.shiftLeft 4238549343 31) 1249510873)))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2353133888 32) 271493666) 64) 429324397763987543) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3309585342 32) 1679384405) 64) (Nat.add (Nat.shiftLeft 1712813333 31) 100274180))) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4011370039 32) 3574647678) 63) (Nat.add (Nat.shiftLeft 2267144084 31) 2048258373)) 126) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2273203212 31) 937754822) 62) (Nat.add (Nat.shiftLeft 2102644919 31) 1967407866))))) 1024) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2686541652 32) 1913631114) 64) (Nat.add (Nat.shiftLeft 1139311120 31) 1875521933)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4248912319 32) 711202533) 64) (Nat.add (Nat.shiftLeft 1109260620 31) 408376516))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2949288325 32) 4249751791) 63) (Nat.add (Nat.shiftLeft 2712174036 31) 442887713)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2284825233 32) 2381663792) 63) (Nat.add (Nat.shiftLeft 4255131671 31) 1923359103)))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2795528084 32) 1681842712) 64) (Nat.add (Nat.shiftLeft 3414065184 31) 799699349)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4182843583 32) 2858555381) 64) 345366099000251395)) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3751059726 31) 2093363707) 63) (Nat.add (Nat.shiftLeft 2697476053 31) 377716306)) 126) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2357110328 31) 1123852705) 63) (Nat.add (Nat.shiftLeft 1599415055 31) 961037294))))))) 4096) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2793955221 32) 71168672) 64) (Nat.add (Nat.shiftLeft 3420340240 31) 933782045)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4048626111 32) 2850166757) 64) (Nat.add (Nat.shiftLeft 1216805124 31) 545132594))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3198813247 31) 1099317629) 63) (Nat.add (Nat.shiftLeft 1355870122 31) 151452833)) 126) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1098732240 31) 499398858) 61) (Nat.add (Nat.shiftLeft 2102660271 30) 580526462)))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2753097552 32) 2217703692) 64) (Nat.add (Nat.shiftLeft 2264834713 31) 1036403093)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4181934586 32) 279060388) 64) 72898334311830738)) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4274524683 31) 2034516927) 63) (Nat.add (Nat.shiftLeft 1405632360 30) 104955217)) 126) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3492801145 31) 58623009) 63) (Nat.add (Nat.shiftLeft 1863345163 31) 2101953455))))) 1023) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2845973492 32) 419936422) 64) (Nat.add (Nat.shiftLeft 2708443284 32) 788143239)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3964814395 32) 2826540981) 64) 734927969308112196)) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3405423904 32) 1607807499) 64) (Nat.add (Nat.shiftLeft 4205077372 32) 1347481514)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3323847732 31) 1710964880) 63) (Nat.add (Nat.shiftLeft 2105807115 30) 983926879)))) 511) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2502110194 32) 2156363344) 64) (Nat.add (Nat.shiftLeft 2356660234 32) 99962417)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3173517367 32) 3844671454) 64) (Nat.add (Nat.shiftLeft 2760407888 32) 2217699984))) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2273072008 32) 1877639573) 64) (Nat.add (Nat.shiftLeft 4249489598 32) 2850561891)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1896604298 31) 1090361444) 62) 430462172668659223))))) 2047) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3846734780 32) 2274982864) 64) (Nat.add (Nat.shiftLeft 2485908096 32) 2206094224)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4270596363 32) 3934544764) 63) (Nat.add (Nat.shiftLeft 1410084746 31) 813890725))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2690602019 32) 737314403) 64) (Nat.add (Nat.shiftLeft 4272199934 31) 638092757)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2288090964 32) 1143974513) 63) 502334568591840299))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3936126332 32) 1401434090) 64) (Nat.add (Nat.shiftLeft 3559651984 31) 283025896)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2947187087 32) 3506905591) 63) (Nat.add (Nat.shiftLeft 1112321930 30) 507637281))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2430571748 32) 1005233731) 64) (Nat.add (Nat.shiftLeft 4238940413 31) 673320924)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3340877738 32) 35603732) 63) (Nat.add (Nat.shiftLeft 3405293072 31) 1873428613))))) 1023) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4249755838 32) 711071701) 64) (Nat.add (Nat.shiftLeft 2308405516 31) 568251412)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2945075333 31) 2024315231) 63) 763648163021110953)) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2287461648 32) 3338576536) 64) (Nat.add (Nat.shiftLeft 3190425149 31) 1779992565)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2735766792 32) 1896739352) 63) (Nat.add (Nat.shiftLeft 2247700612 31) 401944642)))) 511) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4238772319 32) 1423052274) 64) (Nat.add (Nat.shiftLeft 1780284753 30) 212838977)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2247970865 32) 3215532575) 64) (Nat.add (Nat.shiftLeft 3928626641 31) 581000981))) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2564789348 31) 259345474) 63) (Nat.add (Nat.shiftLeft 3207201815 31) 1655072126)) 126) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2785566549 31) 285604172) 62) 900442885150823217))))))))
  | 1 => (OfNat.ofNat (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2164273494 32) 50381248) 64) 564050941975553) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3835174445 32) 2157969408) 64) 353183918654208)) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2684899330 32) 3524333652) 64) 54096092362637520) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1610875393 31) 1081809983) 62) 153122387387289620))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2301624448 32) 2487634) 63) (Nat.add (Nat.shiftLeft 1119857252 31) 529039393)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4171696254 31) 1241648633) 63) (Nat.add (Nat.shiftLeft 1176616616 31) 71264512))) 254) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2197333153 32) 3746898187) 63) (Nat.add (Nat.shiftLeft 3801244542 31) 692475861)) 126) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1644623108 31) 551507219) 62) 503459368727269899)))) 1024) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4069549437 32) 1376792554) 64) 726752249660811814) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4196968543 31) 948183420) 62) (Nat.add (Nat.shiftLeft 1363689128 30) 169967185))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2176598288 32) 799684999) 63) (Nat.add (Nat.shiftLeft 3913425391 31) 1275268074)) 126) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2720103760 31) 70763844) 63) (Nat.add (Nat.shiftLeft 2210309768 31) 801774109)))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4182393582 32) 411443045) 64) (Nat.add (Nat.shiftLeft 1644946080 30) 425678052)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4258550575 31) 1552224494) 62) (Nat.add (Nat.shiftLeft 1275269073 31) 2146088))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2264704392 31) 801788295) 63) (Nat.add (Nat.shiftLeft 3766620351 31) 352529394)) 125) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2424798803 31) 135775525) 62) 142594040446402827))))) 2048) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3927967839 32) 3570469874) 64) (Nat.add (Nat.shiftLeft 2223209809 32) 2285732913)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1469367339 31) 1901146303) 61) 362833325148168148)) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2826425629 32) 267166240) 64) (Nat.add (Nat.shiftLeft 3207210583 31) 1787593086)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2778259284 31) 814086476) 63) (Nat.add (Nat.shiftLeft 1132286608 30) 1071284869)))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4238579807 32) 1412700642) 64) (Nat.add (Nat.shiftLeft 2720103507 32) 70249105)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2515880496 32) 3994600983) 64) (Nat.add (Nat.shiftLeft 3577234170 32) 2753683284))) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2283267377 32) 117090456) 63) (Nat.add (Nat.shiftLeft 1607787035 31) 1900679407)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1620598741 31) 285603146) 62) 896086762084453920)))) 1024) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4238885950 32) 4061169400) 64) (Nat.add (Nat.shiftLeft 2811295692 32) 587983494)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3338578064 32) 1599381771) 63) (Nat.add (Nat.shiftLeft 4204676085 31) 277102452))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2218259784 32) 1119397537) 63) (Nat.add (Nat.shiftLeft 1599415355 31) 1967861951)) 126) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1422684074 31) 1078165122) 62) 592088132728037921))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4246210071 32) 3575450364) 64) (Nat.add (Nat.shiftLeft 2786090901 32) 35371658)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3405686936 32) 3746874395) 63) (Nat.add (Nat.shiftLeft 4069540220 31) 704911317))) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3501181504 31) 1123722264) 63) (Nat.add (Nat.shiftLeft 3751018763 31) 2035495103)) 125) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1343238090 31) 411238048) 61) (Nat.add (Nat.shiftLeft 1357892129 30) 24990416))))))) 4095) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4259582215 32) 3636736431) 64) (Nat.add (Nat.shiftLeft 2846382053 32) 1153629864)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2432520305 32) 200449667) 64) (Nat.add (Nat.shiftLeft 4131459197 32) 3290498553))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2720104017 32) 213854721) 64) (Nat.add (Nat.shiftLeft 2382188592 32) 3190449215)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2854356477 31) 629694356) 63) 73734637888182566))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2949265949 32) 4115599550) 64) (Nat.add (Nat.shiftLeft 2831701925 32) 143096448)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2180591628 31) 401933447) 63) (Nat.add (Nat.shiftLeft 3997403231 31) 712116188))) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3308371882 32) 1715193156) 64) (Nat.add (Nat.shiftLeft 3405554720 32) 2110280219)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3801244030 32) 1376284586) 63) (Nat.add (Nat.shiftLeft 2450389314 31) 570312706))))) 1024) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4238352927 32) 1895842552) 64) (Nat.add (Nat.shiftLeft 2795600712 32) 1109111432)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2172408972 32) 801804556) 63) (Nat.add (Nat.shiftLeft 4115673852 31) 336800754))) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2252594771 32) 279939594) 64) (Nat.add (Nat.shiftLeft 1475693763 30) 798524991)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2250313205 31) 638082964) 63) 150585866681559334))) 510) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3751888983 32) 3844935660) 63) (Nat.add (Nat.shiftLeft 1108402068 31) 545648971)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1123721744 31) 801780103) 62) (Nat.add (Nat.shiftLeft 1820493919 31) 1250528757))) 253) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2219015763 31) 1681380617) 63) 395846487546143109) 126) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4181865151 31) 1414802418) 63) (Nat.add (Nat.shiftLeft 2619440980 31) 70771980)))))) 2047) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3421536272 32) 1871766575) 64) (Nat.add (Nat.shiftLeft 3827878902 31) 814493578)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1283401744 31) 1123853216) 62) (Nat.add (Nat.shiftLeft 1603543579 30) 1017585759))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2848199669 32) 1145289314) 64) (Nat.add (Nat.shiftLeft 1669091844 30) 265880097)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3997307055 32) 2853768697) 63) (Nat.add (Nat.shiftLeft 1393622440 31) 321643162)))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2172211336 32) 1877645717) 64) (Nat.add (Nat.shiftLeft 4115870460 32) 402921429)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2433475232 31) 280898116) 63) (Nat.add (Nat.shiftLeft 1871325575 30) 927027311))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2320107005 32) 1377943336) 64) (Nat.add (Nat.shiftLeft 2217724514 31) 200581144)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4274787083 32) 4068770172) 64) (Nat.add (Nat.shiftLeft 2810740368 31) 143064333))))) 1023) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2246005584 32) 2949267845) 64) (Nat.add (Nat.shiftLeft 4249166015 32) 698630068)) 128) (Nat.add (Nat.shiftLeft 593886165152649488 60) 849632784007844023)) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3893495285 32) 1277214377) 64) 592193787849779104) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3742683659 32) 3935969693) 63) (Nat.add (Nat.shiftLeft 1125183434 31) 1288420998)))) 511) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3405423128 32) 2127044875) 63) (Nat.add (Nat.shiftLeft 3802554846 31) 415637204)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2468995746 31) 851388550) 62) 430456894212645943)) 254) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3577791354 32) 2820235093) 63) (Nat.add (Nat.shiftLeft 1715393312 30) 855351524)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3746902541 31) 2098152126) 62) 723406037243379496))))))))
  | 2 => (OfNat.ofNat (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 566257082961409 50) 556794389) 99) (Nat.add (Nat.shiftLeft 565311123226628 49) 1074552832)) 199) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 483793731641344 48) 74766855811314) 96) (Nat.add (Nat.shiftLeft 26405458935880 45) 2749047518976))) 397) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 574769717188865 50) 424136902968068) 99) (Nat.add (Nat.shiftLeft 283400330938370 49) 422693703254016)) 198) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1061098783246272 49) 317142969057280) 99) (Nat.add (Nat.shiftLeft 739181051513408 49) 129450817929232)))) 794) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 570234219659265 49) 71399603980884) 99) (Nat.add (Nat.shiftLeft 26388279107586 44) 13951933678272)) 198) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 633799801381760 49) 2681066948064) 98) (Nat.add (Nat.shiftLeft 285357627670944 48) 61693045047296))) 395) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 703876420812992 49) 8799918645752) 98) (Nat.add (Nat.shiftLeft 483992239341568 48) 72608569653910)) 197) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 246290964725840 48) 21671981056) 96) (Nat.add (Nat.shiftLeft 70398808948736 47) 278644654592))))))
  | _ => 0
def s2K4 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2492533701 32) 2218788899) 64) (Nat.add (Nat.shiftLeft 3594604320 32) 2644002112)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3278397524 32) 2218359188) 64) (Nat.add (Nat.shiftLeft 2793949132 31) 1364267159))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2563063939 32) 1801475204) 64) (Nat.add (Nat.shiftLeft 2086804613 31) 212317780)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3224407961 32) 87851853) 64) (Nat.add (Nat.shiftLeft 2259224699 31) 1095192652)))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3070562625 32) 852301092) 64) (Nat.add (Nat.shiftLeft 1359604098 30) 342042997)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2487422135 32) 336937025) 64) (Nat.add (Nat.shiftLeft 3813725473 32) 250700164))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2226964266 31) 286029139) 62) (Nat.add (Nat.shiftLeft 1124902726 30) 89264359)) 124) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1260945424 31) 652616019) 62) 892792778661155796)))) 1024) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4112794231 32) 1632928825) 64) (Nat.add (Nat.shiftLeft 3944655120 31) 661003600)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3262865492 31) 1761902280) 63) (Nat.add (Nat.shiftLeft 2846103930 31) 223482087))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3970465825 32) 993036897) 64) 355435453426684672) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2802904682 32) 2290098492) 63) (Nat.add (Nat.shiftLeft 2957652374 31) 1414776913)))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2644010249 32) 175792149) 63) 37685486575432667) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2826969500 31) 355796170) 62) 1105956089896194380)) 254) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1629467304 31) 823032160) 62) (Nat.add (Nat.shiftLeft 1785793758 31) 1699513131)) 124) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1656887300 31) 150836545) 62) 295510815259240166))))) 2047) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2772714140 32) 1682735913) 64) (Nat.add (Nat.shiftLeft 3045610700 32) 1998853440)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2209913002 32) 26113705) 63) (Nat.add (Nat.shiftLeft 2821083891 31) 206882853))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3862778401 32) 3604268293) 64) 751646030203255184) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2786119116 32) 1385832765) 63) (Nat.add (Nat.shiftLeft 2955577742 31) 895554833)))) 511) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2635617604 32) 2194432848) 63) (Nat.add (Nat.shiftLeft 2737599757 31) 688421562)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2560794957 32) 3964314145) 63) (Nat.add (Nat.shiftLeft 2016454664 31) 1131630868))) 253) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2572078114 31) 1378917337) 62) (Nat.add (Nat.shiftLeft 1376814686 30) 415580294)) 125) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2053149796 31) 351453480) 62) (Nat.add (Nat.shiftLeft 1680407953 31) 698487531))))) 1022) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4115170934 32) 1628758537) 64) (Nat.add (Nat.shiftLeft 4078872584 31) 663115009)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1125995472 31) 1108662981) 62) 749996941624067665)) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4079003536 32) 3467393702) 64) (Nat.add (Nat.shiftLeft 3413201352 31) 285554884)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2710076098 32) 2655029323) 63) (Nat.add (Nat.shiftLeft 3966407201 31) 257504568)))) 509) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2189058069 32) 589022592) 64) (Nat.add (Nat.shiftLeft 1670441834 31) 1027687111)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3646173454 32) 1566774530) 63) 323919011896349446)) 254) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2845396364 32) 2853332255) 63) (Nat.add (Nat.shiftLeft 1679065356 30) 945031185)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1273784994 31) 281498852) 61) 441746021720024498)))))) 4095) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2968144005 32) 1522803144) 64) (Nat.add (Nat.shiftLeft 2811625797 31) 567225346)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2755869360 32) 2323743976) 64) (Nat.add (Nat.shiftLeft 3265930769 32) 4079396624))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3817505434 32) 564572426) 64) (Nat.add (Nat.shiftLeft 3559743822 31) 404887435)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1143017160 31) 1632928829) 61) (Nat.add (Nat.shiftLeft 1722001446 30) 384213544)))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2706304042 32) 2724570665) 64) (Nat.add (Nat.shiftLeft 3930621164 32) 3282682903)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2467184776 32) 1322039562) 63) (Nat.add (Nat.shiftLeft 1130848596 30) 554638435))) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2852541387 32) 11081931) 63) (Nat.add (Nat.shiftLeft 2892144707 31) 1263588641)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1928535206 31) 1143207493) 61) 658109296489894091)))) 1024) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3966411331 32) 1034955401) 64) 933019359510723370) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3224409880 32) 3578036858) 63) (Nat.add (Nat.shiftLeft 1624572696 31) 2059938180))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3469490854 32) 1697591690) 63) (Nat.add (Nat.shiftLeft 2567761091 31) 353577433)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2220098598 32) 3860942898) 63) (Nat.add (Nat.shiftLeft 3696518145 31) 20689574)))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2251877030 32) 1679379916) 64) (Nat.add (Nat.shiftLeft 2727485751 32) 2972346500)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 4073392130 32) 326838916) 63) (Nat.add (Nat.shiftLeft 1117509970 30) 2137624))) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2854630347 31) 5441639) 63) (Nat.add (Nat.shiftLeft 1175802162 31) 1823088908)) 126) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2185061588 31) 1619409063) 62) (Nat.add (Nat.shiftLeft 1356082741 31) 111224403)))))) 2047) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2869731609 32) 1787460234) 64) (Nat.add (Nat.shiftLeft 2235314218 32) 2299370180)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2249814504 31) 889860751) 63) 903704288821250602)) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3886419272 32) 282285284) 63) (Nat.add (Nat.shiftLeft 1108668098 30) 713622744)) 126) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3299451413 31) 898122512) 63) (Nat.add (Nat.shiftLeft 3008698628 31) 541846634)))) 512) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2724543920 32) 708975802) 64) (Nat.add (Nat.shiftLeft 3341361682 32) 4078479385)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2534987044 32) 1115054357) 63) 73942982300144571)) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2852684575 32) 843745684) 63) (Nat.add (Nat.shiftLeft 4106234242 31) 163416404)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2563673130 31) 1261491476) 63) (Nat.add (Nat.shiftLeft 3306490736 31) 686426646))))) 1023) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3835987970 32) 325259944) 64) (Nat.add (Nat.shiftLeft 2557061738 32) 277190186)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1380201285 31) 541231181) 62) (Nat.add (Nat.shiftLeft 1445023792 31) 1273784994))) 256) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2188928332 32) 285800851) 64) (Nat.add (Nat.shiftLeft 2785566252 31) 411050127)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3642045575 32) 1884361748) 63) (Nat.add (Nat.shiftLeft 1373840036 30) 571667244)))) 511) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2258193324 32) 1655062926) 64) (Nat.add (Nat.shiftLeft 1397806121 31) 1992337958)) 128) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 2812676433 32) 848271685) 63) (Nat.add (Nat.shiftLeft 1154104932 31) 1248363706))) 255) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 3341427227 32) 2567610640) 64) (Nat.add (Nat.shiftLeft 3999950976 32) 565815530)) 127) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 1353139797 31) 42497548) 61) (Nat.add (Nat.shiftLeft 1145049306 30) 891322640)))))))))
  | 1 => (OfNat.ofNat (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 261209672014890752 58) 15880812375318632) 116) (Nat.add (Nat.shiftLeft 108125630419436173 56) 141012905859132)) 231) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 72339344451442700 56) 1706560275365888) 112) (Nat.add (Nat.shiftLeft 40558819771689409 56) 46550026942298649))) 463) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 144679787355451752 58) 121984304002704384) 116) (Nat.add (Nat.shiftLeft 144289468196585472 58) 231950980130963496)) 231) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 144484074243788800 57) 20266215621559308) 114) (Nat.add (Nat.shiftLeft 72068322871476256 56) 11008860735185480)))) 925) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 173463352645846407 57) 77828038698469377) 115) (Nat.add (Nat.shiftLeft 123878676579238240 57) 96757527221120)) 229) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 92887999193694540 57) 18356557255378602) 113) (Nat.add (Nat.shiftLeft 91814770680137035 56) 13958682186367772))) 458) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 190387693820869284 57) 36904371481684445) 114) (Nat.add (Nat.shiftLeft 75057715913466248 57) 38013704687859965)) 228) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 84024822038430354 57) 18705309844639073) 114) (Nat.add (Nat.shiftLeft 89299322500826124 56) 36658148589767793))))) 1851) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 187631801998543489 58) 5342709638356268) 116) (Nat.add (Nat.shiftLeft 76706436081288353 56) 30129240720883120)) 231) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 190999274092894343 57) 135144307350752657) 114) (Nat.add (Nat.shiftLeft 36065693642670486 55) 31896334156923273))) 462) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 144262791768416789 57) 114279966910076981) 115) (Nat.add (Nat.shiftLeft 81656251448037411 57) 111616485901479978)) 229) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 154902956564056186 57) 61028394014695700) 114) (Nat.add (Nat.shiftLeft 127254875837990989 57) 78977113895293776)))) 925) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 148802981759623567 58) 100227636214451282) 116) (Nat.add (Nat.shiftLeft 153468392220722610 57) 108140869086219603)) 231) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 228686668671792517 57) 27305415522944537) 114) (Nat.add (Nat.shiftLeft 22355315888724522 54) 715117141527104))) 462) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 149651266267533164 58) 11920967088021538) 115) (Nat.add (Nat.shiftLeft 60051224292178272 56) 5929708780803080)) 231) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 272082717567150786 57) 23797992718124081) 115) (Nat.add (Nat.shiftLeft 231746352104370513 57) 37886314180938341)))))) 3701) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 169663621290513158 58) 190351010041578014) 116) (Nat.add (Nat.shiftLeft 259847720571636745 58) 155520348147262515)) 231) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 228560568980122018 58) 582651717622095) 115) (Nat.add (Nat.shiftLeft 85579804906390304 57) 19196671158465181))) 463) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 171652603044236626 58) 19098895823159870) 116) (Nat.add (Nat.shiftLeft 229268658294919826 57) 18750403713972713)) 231) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 170152794288378644 58) 74847619079759750) 115) (Nat.add (Nat.shiftLeft 23841921428378636 55) 16504341200916204)))) 925) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 191864888210121753 58) 106028140204056740) 115) (Nat.add (Nat.shiftLeft 153131625983050273 57) 33040140302144903)) 231) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 189258037547524500 57) 132159460698867253) 115) (Nat.add (Nat.shiftLeft 37203613655974951 55) 23363149198486538))) 461) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 182682674801420403 58) 210729135532322954) 115) (Nat.add (Nat.shiftLeft 45561751844832059 55) 24863550748910741)) 230) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 76768006323323484 57) 57035681038018656) 113) (Nat.add (Nat.shiftLeft 18346664335576296 55) 27396333869829204))))) 1850) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 172596051617285356 58) 218607136889528856) 116) (Nat.add (Nat.shiftLeft 150769858053805003 58) 7494697474853489)) 231) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 125142230515217765 57) 9152581257831560) 113) (Nat.add (Nat.shiftLeft 43725950931890272 56) 22607100279018508))) 462) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 260129101079427782 58) 46171136442139237) 115) (Nat.add (Nat.shiftLeft 69120058813015577 56) 18633196277343435)) 230) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 106580766789364904 57) 72130683116786473) 114) (Nat.add (Nat.shiftLeft 133747068577434658 57) 92468315079836685)))) 924) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 183065430995153608 58) 110429875850483918) 115) (Nat.add (Nat.shiftLeft 193876963015698344 57) 94778882523738835)) 231) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 93540145114203407 57) 28632013502186730) 114) (Nat.add (Nat.shiftLeft 110148560226754830 57) 28494053922342110))) 461) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 221424703750564514 58) 37291896057631219) 115) (Nat.add (Nat.shiftLeft 73536211277449297 56) 2526210970629923)) 230) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 95704900097618444 57) 93955753875945265) 113) (Nat.add (Nat.shiftLeft 41817791263477764 56) 17510977877610329))))))))
  | _ => 0
def s2K3 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 34397490212 36) 23624680057) 71) (Nat.add (Nat.shiftLeft 5639309329 32) 169667361)) 143) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 53764247751 36) 27125948686) 71) (Nat.add (Nat.shiftLeft 40997660296 35) 282594403))) 286) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 38923417642 35) 4128589891) 71) (Nat.add (Nat.shiftLeft 56921436450 35) 70550304)) 141) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 53292835265 35) 10841270850) 70) (Nat.add (Nat.shiftLeft 16662428418 33) 5507367402)))) 572) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 37329858966 36) 3578103875) 71) (Nat.add (Nat.shiftLeft 13574663585 33) 5647837794)) 143) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 62320156680 36) 25994418309) 71) (Nat.add (Nat.shiftLeft 18466669320 35) 25858425825))) 286) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 43364952328 35) 15092075170) 71) (Nat.add (Nat.shiftLeft 26870156389 35) 10848642645)) 142) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 37478893696 35) 4538279440) 70) (Nat.add (Nat.shiftLeft 17721207435 35) 20487356432))))))
  | _ => 0
def s2K2 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 393 1000000000000000000) 660264263531349187) 1000000000000000000) 764151328277917317) 1000000000000000000) 655371292393949251))
  | _ => 0
def s2N (k : Nat) : Nat :=
  match k with
  | 7 => 1
  | 6 => 40
  | 5 => 586
  | 4 => 379
  | 3 => 22
  | 2 => 3
  | _ => 0
def s2R (k i : Nat) : Nat :=
  match k with
  | 7 => packedAt s2K7 (i*5) 5
  | 6 => packedAt s2K6 (i*16) 16
  | 5 => packedAt s2K5 (i*27) 27
  | 4 => packedAt s2K4 (i*38) 38
  | 3 => packedAt s2K3 (i*49) 49
  | 2 => packedAt s2K2 (i*60) 60
  | _ => 0
def s2I (k h : Nat) : Nat :=
  match k with
  | 7 => 2*((h/1+packedAt s2K7 (5+(h % 1)*1) 1) % 1)
  | 6 => 2*((h/27+packedAt s2K6 (640+(h % 27)*6) 6) % 40)
  | 5 => 2*((h/216+packedAt s2K5 (15822+(h % 216)*10) 10) % 586)
  | 4 => 2*((h/133+packedAt s2K4 (14402+(h % 133)*9) 9) % 379)
  | 3 => 2*((h/14+packedAt s2K3 (1078+(h % 14)*5) 5) % 22)
  | 2 => 2*((h/8+packedAt s2K2 (180+(h % 8)*2) 2) % 3)
  | _ => 0
def s2Pos : Nat → Bits
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 2854149658 1000000000000000000) 197417218623101599) 1000000000000000000) 590081115204820543))
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 2876793429 1000000000000000000) 616587083984739685) 1000000000000000000) 795361790513767367))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 22300745 1000000000000000000) 198530623136700033) 1000000000000000000) 440933918483283967))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5686690046 1000000000000000000) 892936709696983484) 1000000000000000000) 398033785453413368))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5708990749 1000000000000000000) 556191750130814939) 1000000000000000000) 865461293290880000))
  | _ => 0
def s2Neg : Nat → Bits
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 137044177 1000000000000000000) 686683453765447558) 1000000000000000000) 53944504950918683))
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 940143826 1000000000000000000) 564078067864448822) 1000000000000000000) 423225734398042821))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 1885861648 1000000000000000000) 439666787681286782) 1000000000000000000) 941969801151559022))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 549397294 1000000000000000000) 333812308318877173) 1000000000000000000) 136358126565065648))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 2157860492 1000000000000000000) 753628682243756507) 1000000000000000000) 70949619997202432))
  | _ => 0
def s2Atlas : Atlas := ⟨7,rawDecor 59 s2Pos s2Neg, (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 12513953324 1000000000000000000) 958912915768653052) 1000000000000000000) 743037737911156129) 1000000000000000000) 993567760946239387) 1000000000000000000) 846365941847516742) 1000000000000000000) 451974397390897264) 1000000000000000000) 884572921803091930) 1000000000000000000) 273067843655835827) 1000000000000000000) 904257150532225024)), s2N, s2R, (fun _ _ => 0), s2I, []⟩
end PEqualNP.Outside.L_meta_123138.Source
namespace PEqualNP.Outside.L_meta_123138.Source
open PEqualNP.Outside.L_meta_123138.Source.Model
def s3K3 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s3N (k : Nat) : Nat :=
  match k with
  | 3 => 1
  | _ => 0
def s3R (k i : Nat) : Nat :=
  match k with
  | 3 => packedAt s3K3 (i*5) 5
  | _ => 0
def s3I (k h : Nat) : Nat :=
  match k with
  | 3 => 2*((h/1+packedAt s3K3 (5+(h % 1)*1) 1) % 1)
  | _ => 0
def s3Pos : Nat → Bits
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 4304038463 1000000000000000000) 858908620081463676) 1000000000000000000) 902860245224902259))
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5687038391 1000000000000000000) 27512474058756221) 1000000000000000000) 311184848287462300))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5708990770 1000000000000000000) 823839523923660048) 1000000000000000000) 568256194209153023))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 348447 1000000000000000000) 814501580502869898) 1000000000000000000) 633438542388233184))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5708642321 1000000000000000000) 680115018547757838) 1000000000000000000) 586715814284491776))
  | _ => 0
def s3Neg : Nat → Bits
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 1830844881 1000000000000000000) 851887968129144384) 1000000000000000000) 884055021717669425))
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 2994670801 1000000000000000000) 570293547092488187) 1000000000000000000) 895556509505704596))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 181390940 1000000000000000000) 531488933801514780) 1000000000000000000) 498138566322301258))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 996785442 1000000000000000000) 319325043758263459) 1000000000000000000) 76729222802605024))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 1087427504 1000000000000000000) 848372996380193660) 1000000000000000000) 142785369051200512))
  | _ => 0
def s3Atlas : Atlas := ⟨3,rawDecor 55 s3Pos s3Neg, (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 12513942835 1000000000000000000) 723749806214342254) 1000000000000000000) 520165803503689773) 1000000000000000000) 835333308754368366) 1000000000000000000) 677213225808480227) 1000000000000000000) 97612783250438395) 1000000000000000000) 975850389100064714) 1000000000000000000) 604126047350998463) 1000000000000000000) 243740833017553120)), s3N, s3R, (fun _ _ => 0), s3I, []⟩
end PEqualNP.Outside.L_meta_123138.Source
namespace PEqualNP.Outside.L_meta_123138.Source
open PEqualNP.Outside.L_meta_123138.Source.Model
def s4K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s4K4 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 6 1000000000000000000) 687679680016958755) 1000000000000000000) 518509672963489347))
  | _ => 0
def s4K3 : Nat → Nat
  | 0 => 0x31a84994b54843
  | _ => 0
def s4N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 6
  | 3 => 2
  | _ => 0
def s4R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt s4K5 (i*5) 5
  | 4 => packedAt s4K4 (i*16) 16
  | 3 => packedAt s4K3 (i*27) 27
  | _ => 0
def s4I (k h : Nat) : Nat :=
  match k with
  | 5 => 2*((h/1+packedAt s4K5 (5+(h % 1)*1) 1) % 1)
  | 4 => 2*((h/9+packedAt s4K4 (96+(h % 9)*3) 3) % 6)
  | 3 => 2*((h/14+packedAt s4K3 (54+(h % 14)*1) 1) % 2)
  | _ => 0
def s4Pos : Nat → Bits
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 89181543 1000000000000000000) 3748657033703660) 1000000000000000000) 657303740287497203))
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5621181251 1000000000000000000) 639130951051758233) 1000000000000000000) 469738748073856252))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5708990765 1000000000000000000) 673081040257114582) 1000000000000000000) 840800017150770975))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 1393796 1000000000000000000) 408755932123827004) 1000000000000000000) 430209245289254880))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5707596974 1000000000000000000) 248932627937398123) 1000000000000000000) 347111143555461120))
  | _ => 0
def s4Neg : Nat → Bits
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 1614388756 1000000000000000000) 510540064792363905) 1000000000000000000) 862872423800967537))
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 560701664 1000000000000000000) 501210897217600893) 1000000000000000000) 883554987624187060))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 725563759 1000000000000000000) 540531957444387406) 1000000000000000000) 667148885198154250))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 3987141771 1000000000000000000) 680396877864977673) 1000000000000000000) 685435932565180352))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 4349710019 1000000000000000000) 503126107352392136) 1000000000000000000) 844311058096975872))
  | _ => 0
def s4Atlas : Atlas := ⟨5,rawDecor 47 s4Pos s4Neg, (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 12511089807 1000000000000000000) 386201145357165436) 1000000000000000000) 837413343141471453) 1000000000000000000) 3284693476742370) 1000000000000000000) 243154005927646868) 1000000000000000000) 263413752617055635) 1000000000000000000) 896493351977418360) 1000000000000000000) 229229189411179081) 1000000000000000000) 972001505984702688)), s4N, s4R, (fun _ _ => 0), s4I, []⟩
end PEqualNP.Outside.L_meta_123138.Source
namespace PEqualNP.Outside.L_meta_123138.Source
open PEqualNP.Outside.L_meta_123138.Source.Model
def s5K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s5K4 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 1 1000000000000000000) 342208796504607401) 1000000000000000000) 433411783251647794))
  | _ => 0
def s5K3 : Nat → Nat
  | 0 => 0x31a84994b54843
  | _ => 0
def s5N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 6
  | 3 => 2
  | _ => 0
def s5R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt s5K5 (i*5) 5
  | 4 => packedAt s5K4 (i*16) 16
  | 3 => packedAt s5K3 (i*27) 27
  | _ => 0
def s5I (k h : Nat) : Nat :=
  match k with
  | 5 => 2*((h/1+packedAt s5K5 (5+(h % 1)*1) 1) % 1)
  | 4 => 2*((h/9+packedAt s5K4 (96+(h % 9)*3) 3) % 6)
  | 3 => 2*((h/1+packedAt s5K3 (54+(h % 1)*1) 1) % 2)
  | _ => 0
def s5Pos : Nat → Bits
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 89181543 1000000000000000000) 3748657033703660) 1000000000000000000) 657303740287497203))
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5621181251 1000000000000000000) 639130951051758233) 1000000000000000000) 469738748073856252))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5708990765 1000000000000000000) 673081040257114582) 1000000000000000000) 840800017150770975))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 1393796 1000000000000000000) 408755932123827004) 1000000000000000000) 430209245289254880))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5707596974 1000000000000000000) 248932627937398123) 1000000000000000000) 347111143555461120))
  | _ => 0
def s5Neg : Nat → Bits
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 1614388756 1000000000000000000) 510540064792363905) 1000000000000000000) 862872423800967537))
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 560701664 1000000000000000000) 501210897217600893) 1000000000000000000) 883554987624187060))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 725563759 1000000000000000000) 540531957444387406) 1000000000000000000) 667148885198154250))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 3987141771 1000000000000000000) 680396877864977673) 1000000000000000000) 685435932565180352))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 4349710019 1000000000000000000) 503126107352392136) 1000000000000000000) 844311058096975872))
  | _ => 0
def s5Atlas : Atlas := ⟨5,rawDecor 31 s5Pos s5Neg, (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 12511085012 1000000000000000000) 453593841641128842) 1000000000000000000) 693257077897651550) 1000000000000000000) 473861576336114042) 1000000000000000000) 102773222823690934) 1000000000000000000) 694209636628095894) 1000000000000000000) 80402548284916063) 1000000000000000000) 995366564273637329) 1000000000000000000) 39849971611920608)), s5N, s5R, (fun _ _ => 0), s5I, []⟩
end PEqualNP.Outside.L_meta_123138.Source
namespace PEqualNP.Outside.L_meta_123138.Source
open PEqualNP.Outside.L_meta_123138.Source.Model
def q1K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def q1K4 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 126365410 1000000000000000000) 987478226645358693) 1000000000000000000) 257502088872437569) 1000000000000000000) 416993252709761178) 1000000000000000000) 934195652418205968))
  | _ => 0
def q1K3 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 880 1000000000000000000) 63199152418437358) 1000000000000000000) 120639707490851870) 1000000000000000000) 813178869977721652) 1000000000000000000) 359108096430025838) 1000000000000000000) 686740621423887392))
  | _ => 0
def q1N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 14
  | 3 => 9
  | _ => 0
def q1R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt q1K5 (i*5) 5
  | 4 => packedAt q1K4 (i*16) 16
  | 3 => packedAt q1K3 (i*27) 27
  | _ => 0
def q1I (k h : Nat) : Nat :=
  match k with
  | 5 => 2*((h/1+packedAt q1K5 (5+(h % 1)*1) 1) % 1)
  | 4 => 2*((h/11+packedAt q1K4 (224+(h % 11)*4) 4) % 14)
  | 3 => 2*((h/17+packedAt q1K3 (243+(h % 17)*4) 4) % 9)
  | _ => 0
def q1Pos : Nat → Bits
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 2033339910 1000000000000000000) 219297913382943838) 1000000000000000000) 685384249545476686))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 3563937504 1000000000000000000) 379766076071494817) 1000000000000000000) 776578659138145395))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5083350330 1000000000000000000) 608663913213941867) 1000000000000000000) 689322544174756764))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 89039645 1000000000000000000) 252808462138455230) 1000000000000000000) 705213437009953760))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5619798679 1000000000000000000) 65458184785184136) 1000000000000000000) 820698384551115776))
  | _ => 0
def q1Neg : Nat → Bits
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 3709107782 1000000000000000000) 92702000682388781) 1000000000000000000) 506433994267183686))
  | 2 => 0x0
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 178754793 1000000000000000000) 561318193198504773) 1000000000000000000) 377734259787174040))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 2586944382 1000000000000000000) 167231233530149422) 1000000000000000000) 798040577414955872))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 60920253 1000000000000000000) 858431366814067874) 1000000000000000000) 310543306595331072))
  | _ => 0
def q1Atlas : Atlas := ⟨5,rawDecor 62 q1Pos q1Neg, (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13407807883 1000000000000000000) 115653764179888848) 1000000000000000000) 85513088430726658) 1000000000000000000) 559730972004111533) 1000000000000000000) 465121573312941576) 1000000000000000000) 586921420701299271) 1000000000000000000) 965803770741771297) 1000000000000000000) 165520725188727934) 1000000000000000000) 431239720957705456)), q1N, q1R, (fun _ _ => 0), q1I, []⟩
end PEqualNP.Outside.L_meta_123138.Source
namespace PEqualNP.Outside.L_meta_123138.Source
open PEqualNP.Outside.L_meta_123138.Source.Model
def q3K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def q3K4 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 170956344654747 1000000000000000000) 743679625987024581) 1000000000000000000) 113734610678134923) 1000000000000000000) 138101748141323479) 1000000000000000000) 760955492378139953))
  | _ => 0
def q3K3 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 3979557225955999 1000000000000000000) 713674569814138185) 1000000000000000000) 796411926683858358) 1000000000000000000) 656322417240742842) 1000000000000000000) 847136911450260512))
  | _ => 0
def q3N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 14
  | 3 => 9
  | _ => 0
def q3R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt q3K5 (i*5) 5
  | 4 => packedAt q3K4 (i*16) 16
  | 3 => packedAt q3K3 (i*27) 27
  | _ => 0
def q3I (k h : Nat) : Nat :=
  match k with
  | 5 => 2*((h/1+packedAt q3K5 (5+(h % 1)*1) 1) % 1)
  | 4 => 2*((h/18+packedAt q3K4 (224+(h % 18)*4) 4) % 14)
  | 3 => 2*((h/17+packedAt q3K3 (243+(h % 17)*4) 4) % 9)
  | _ => 0
def q3Pos : Nat → Bits
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 2033339910 1000000000000000000) 219297913382943838) 1000000000000000000) 685384249545476686))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 3563937504 1000000000000000000) 379766076071494817) 1000000000000000000) 776578659138145395))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5083350330 1000000000000000000) 608663913213941867) 1000000000000000000) 689322544174756764))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 89039645 1000000000000000000) 252808462138455230) 1000000000000000000) 705213437009953760))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5619798679 1000000000000000000) 65458184785184136) 1000000000000000000) 820698384551115776))
  | _ => 0
def q3Neg : Nat → Bits
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 3709107782 1000000000000000000) 92702000682388781) 1000000000000000000) 506433994267183686))
  | 2 => 0x0
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 178754793 1000000000000000000) 561318193198504773) 1000000000000000000) 377734259787174040))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 2586944382 1000000000000000000) 167231233530149422) 1000000000000000000) 798040577414955872))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 60920253 1000000000000000000) 858431366814067874) 1000000000000000000) 310543306595331072))
  | _ => 0
def q3Atlas : Atlas := ⟨5,rawDecor 61 q3Pos q3Neg, (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13407807883 1000000000000000000) 115653392038462008) 1000000000000000000) 734785107003109847) 1000000000000000000) 347436025159240967) 1000000000000000000) 893238478743596426) 1000000000000000000) 372980637915369370) 1000000000000000000) 122603850703236212) 1000000000000000000) 900675026193130681) 1000000000000000000) 225185654897441520)), q3N, q3R, (fun _ _ => 0), q3I, []⟩
end PEqualNP.Outside.L_meta_123138.Source
namespace PEqualNP.Outside.L_meta_123138.Source
open PEqualNP.Outside.L_meta_123138.Source.Model
def gbK8 : Nat → Nat
  | 0 => 0x3f
  | _ => 0
def gbHint : Nat → Nat
  | 0 => 0x0
  | _ => 0
def gbN (k : Nat) : Nat :=
  match k with
  | 8 => 1
  | _ => 0
def gbR (k i : Nat) : Nat :=
  match k with
  | 8 => packedAt gbK8 (i*15) 6
  | _ => 0
def gbH (k i : Nat) : Nat :=
  match k with
  | 8 => gbHint (packedAt gbK8 (i*15+6) 9)
  | _ => 0
def gbI (k h : Nat) : Nat :=
  match k with
  | 8 => 2*((h/1+packedAt gbK8 (15+(h % 1)*1) 1) % 1)
  | _ => 0
def gbPos : Nat → Bits
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 355439899 1000000000000000000) 439149649789710948) 1000000000000000000) 884643269684704243))
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5357732596 1000000000000000000) 76086267227798282) 1000000000000000000) 583184149356596476))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5708990430 1000000000000000000) 542770677508142974) 1000000000000000000) 439095717899403039))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5575186 1000000000000000000) 298334601377753072) 1000000000000000000) 312140503552233440))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5575186 1000000000000000000) 299632635978343301) 1000000000000000000) 20090991055466496))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 5703415584 1000000000000000000) 524206868447759948) 1000000000000000000) 247832853596864512))
  | _ => 0
def gbNeg : Nat → Bits
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 2906067619 1000000000000000000) 257938625283564656) 1000000000000000000) 171865669586325873))
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 3257411598 1000000000000000000) 331438051931086570) 1000000000000000000) 666501711955313844))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 996099726 1000000000000000000) 696833823845485484) 1000000000000000000) 923914966817352202))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 93118816 1000000000000000000) 251698906102588941) 1000000000000000000) 605774012198817728))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 183914755 1000000000000000000) 354734692587167538) 1000000000000000000) 678806813107679232))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 4616962046 1000000000000000000) 119070108023452359) 1000000000000000000) 965752807724679168))
  | _ => 0
def gbRaw : List Sig := (rawDecor 63 gbPos gbNeg).map Prod.fst
def gbPools : List BoundPool := [((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4469269309 1000000000000000000) 980865699858008332) 1000000000000000000) 735282042493121940) 1000000000000000000) 197464459241187147) 1000000000000000000) 907254676691182325) 1000000000000000000) 600624766055634475) 1000000000000000000) 896677286062162016) 1000000000000000000) 951251294270648856) 1000000000000000000) 648811216335361365)), 6, 0, gbRaw),((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 8938538619 1000000000000000000) 961731399716016665) 1000000000000000000) 470564084986243880) 1000000000000000000) 394928918482374295) 1000000000000000000) 814509353382364651) 1000000000000000000) 201249532111268951) 1000000000000000000) 793354572124324033) 1000000000000000000) 902502588541297713) 1000000000000000000) 297622432670722730)), 6, 0, gbRaw),((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 2681561585 1000000000000000000) 988519419914804999) 1000000000000000000) 641169225495873164) 1000000000000000000) 118478675544712288) 1000000000000000000) 744352806014709395) 1000000000000000000) 360374859633380685) 1000000000000000000) 538006371637297210) 1000000000000000000) 170750776562389313) 1000000000000000000) 989286729801216819)), 6, 0, gbRaw),((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 10726246343 1000000000000000000) 954077679659219998) 1000000000000000000) 564676901983492656) 1000000000000000000) 473914702178849154) 1000000000000000000) 977411224058837581) 1000000000000000000) 441499438533522742) 1000000000000000000) 152025486549188840) 1000000000000000000) 683003106249557255) 1000000000000000000) 957146919204867276)), 6, 0, gbRaw),((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 788694584 1000000000000000000) 114270417622001470) 1000000000000000000) 482696831028197989) 1000000000000000000) 446611375160209496) 1000000000000000000) 689515531180796880) 1000000000000000000) 988345546950994319) 1000000000000000000) 275884226952146238) 1000000000000000000) 285514934283055680) 1000000000000000000) 585084332294475535)), 8, 0, gbRaw)]
def gbAtlas : Atlas := ⟨8,rawDecor 63 gbPos gbNeg, (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 12513954024 1000000000000000000) 241276251141613315) 1000000000000000000) 251980778917824650) 1000000000000000000) 49410325585377859) 1000000000000000000) 652433850447793231) 1000000000000000000) 138821406863724810) 1000000000000000000) 885630313963997075) 1000000000000000000) 864066225116523800) 1000000000000000000) 339470567197436128)), gbN, gbR, gbH, gbI, gbPools⟩
end PEqualNP.Outside.L_meta_123138.Source
namespace PEqualNP.Outside.L_meta_123138.Source
open PEqualNP.Outside.L_meta_123138.Source.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_3_0 : Interval s0Atlas 3 0 3 := block_range (n:=3) (by decide +kernel)
theorem alls0_3 : Interval s0Atlas 3 0 3 := bs0_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_4_0 : Interval s0Atlas 4 0 14 := block_range (n:=14) (by decide +kernel)
theorem alls0_4 : Interval s0Atlas 4 0 14 := bs0_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_5_0 : Interval s0Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls0_5 : Interval s0Atlas 5 0 1 := bs0_5_0
theorem alls0 : ∀ k ≤ 5, ∀ i < count s0Atlas k, checkRow s0Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls0_3 i (by omega) hi
  · exact alls0_4 i (by omega) hi
  · exact alls0_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_3_0 : Interval s1Atlas 3 0 3 := block_range (n:=3) (by decide +kernel)
theorem alls1_3 : Interval s1Atlas 3 0 3 := bs1_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_4_0 : Interval s1Atlas 4 0 14 := block_range (n:=14) (by decide +kernel)
theorem alls1_4 : Interval s1Atlas 4 0 14 := bs1_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_5_0 : Interval s1Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls1_5 : Interval s1Atlas 5 0 1 := bs1_5_0
theorem alls1 : ∀ k ≤ 5, ∀ i < count s1Atlas k, checkRow s1Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls1_3 i (by omega) hi
  · exact alls1_4 i (by omega) hi
  · exact alls1_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_2_0 : Interval s2Atlas 2 0 3 := block_range (n:=3) (by decide +kernel)
theorem alls2_2 : Interval s2Atlas 2 0 3 := bs2_2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_3_0 : Interval s2Atlas 3 0 22 := block_range (n:=22) (by decide +kernel)
theorem alls2_3 : Interval s2Atlas 3 0 22 := bs2_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_4_0 : Interval s2Atlas 4 0 96 := block_range (n:=96) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_4_96 : Interval s2Atlas 4 96 96 := block_range (n:=96) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_4_192 : Interval s2Atlas 4 192 96 := block_range (n:=96) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_4_288 : Interval s2Atlas 4 288 91 := block_range (n:=91) (by decide +kernel)
theorem alls2_4 : Interval s2Atlas 4 0 379 := (concat (concat bs2_4_0 bs2_4_96) (concat bs2_4_192 bs2_4_288))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_5_0 : Interval s2Atlas 5 0 96 := block_range (n:=96) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_5_96 : Interval s2Atlas 5 96 96 := block_range (n:=96) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_5_192 : Interval s2Atlas 5 192 96 := block_range (n:=96) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_5_288 : Interval s2Atlas 5 288 96 := block_range (n:=96) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_5_384 : Interval s2Atlas 5 384 96 := block_range (n:=96) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_5_480 : Interval s2Atlas 5 480 96 := block_range (n:=96) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_5_576 : Interval s2Atlas 5 576 10 := block_range (n:=10) (by decide +kernel)
theorem alls2_5 : Interval s2Atlas 5 0 586 := (concat (concat bs2_5_0 (concat bs2_5_96 bs2_5_192)) (concat (concat bs2_5_288 bs2_5_384) (concat bs2_5_480 bs2_5_576)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_6_0 : Interval s2Atlas 6 0 40 := block_range (n:=40) (by decide +kernel)
theorem alls2_6 : Interval s2Atlas 6 0 40 := bs2_6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_7_0 : Interval s2Atlas 7 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls2_7 : Interval s2Atlas 7 0 1 := bs2_7_0
theorem alls2 : ∀ k ≤ 7, ∀ i < count s2Atlas k, checkRow s2Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls2_2 i (by omega) hi
  · exact alls2_3 i (by omega) hi
  · exact alls2_4 i (by omega) hi
  · exact alls2_5 i (by omega) hi
  · exact alls2_6 i (by omega) hi
  · exact alls2_7 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs3_3_0 : Interval s3Atlas 3 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls3_3 : Interval s3Atlas 3 0 1 := bs3_3_0
theorem alls3 : ∀ k ≤ 3, ∀ i < count s3Atlas k, checkRow s3Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls3_3 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs4_3_0 : Interval s4Atlas 3 0 2 := block_range (n:=2) (by decide +kernel)
theorem alls4_3 : Interval s4Atlas 3 0 2 := bs4_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs4_4_0 : Interval s4Atlas 4 0 6 := block_range (n:=6) (by decide +kernel)
theorem alls4_4 : Interval s4Atlas 4 0 6 := bs4_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs4_5_0 : Interval s4Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls4_5 : Interval s4Atlas 5 0 1 := bs4_5_0
theorem alls4 : ∀ k ≤ 5, ∀ i < count s4Atlas k, checkRow s4Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls4_3 i (by omega) hi
  · exact alls4_4 i (by omega) hi
  · exact alls4_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_3_0 : Interval s5Atlas 3 0 2 := block_range (n:=2) (by decide +kernel)
theorem alls5_3 : Interval s5Atlas 3 0 2 := bs5_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_4_0 : Interval s5Atlas 4 0 6 := block_range (n:=6) (by decide +kernel)
theorem alls5_4 : Interval s5Atlas 4 0 6 := bs5_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_5_0 : Interval s5Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls5_5 : Interval s5Atlas 5 0 1 := bs5_5_0
theorem alls5 : ∀ k ≤ 5, ∀ i < count s5Atlas k, checkRow s5Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls5_3 i (by omega) hi
  · exact alls5_4 i (by omega) hi
  · exact alls5_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bq1_3_0 : Interval q1Atlas 3 0 9 := block_range (n:=9) (by decide +kernel)
theorem allq1_3 : Interval q1Atlas 3 0 9 := bq1_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bq1_4_0 : Interval q1Atlas 4 0 14 := block_range (n:=14) (by decide +kernel)
theorem allq1_4 : Interval q1Atlas 4 0 14 := bq1_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bq1_5_0 : Interval q1Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem allq1_5 : Interval q1Atlas 5 0 1 := bq1_5_0
theorem allq1 : ∀ k ≤ 5, ∀ i < count q1Atlas k, checkRow q1Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact allq1_3 i (by omega) hi
  · exact allq1_4 i (by omega) hi
  · exact allq1_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bq3_3_0 : Interval q3Atlas 3 0 9 := block_range (n:=9) (by decide +kernel)
theorem allq3_3 : Interval q3Atlas 3 0 9 := bq3_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bq3_4_0 : Interval q3Atlas 4 0 14 := block_range (n:=14) (by decide +kernel)
theorem allq3_4 : Interval q3Atlas 4 0 14 := bq3_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bq3_5_0 : Interval q3Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem allq3_5 : Interval q3Atlas 5 0 1 := bq3_5_0
theorem allq3 : ∀ k ≤ 5, ∀ i < count q3Atlas k, checkRow q3Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact allq3_3 i (by omega) hi
  · exact allq3_4 i (by omega) hi
  · exact allq3_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_8_0 : Interval gbAtlas 8 0 1 := block_range (n:=1) (by decide +kernel)
theorem allgb_8 : Interval gbAtlas 8 0 1 := bgb_8_0
theorem allgb : ∀ k ≤ 8, ∀ i < count gbAtlas k, checkRow gbAtlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact allgb_8 i (by omega) hi
def Complete (g : Atlas) := ∀ k ≤ top g, ∀ i < count g k, checkRow g k i = true
theorem frozen {g : Atlas} {p n} (ready : Ready g p n) (complete : Complete g)
    (atRoot : vals g (top g) 0 = roots g) (row : 0 < count g (top g))
    (xs : List (Sig × Row × Row)) (pr : proper (target g))
    (test : checkEssential (target g) (roots g) xs=true) (names : xs.map Prod.fst=roots g) :
    Lower true (roots g) (target g) (top g+1) := by
  apply lower_impossible pr (essential_plain test).1 (essential_plain test).2
  · intro a ha
    exact essential_ok test a (List.mem_toFinset.mpr (names ▸ ha))
  · rw [←atRoot]
    exact checked ready _ complete 0 row

theorem bounds0 (cert : Complete s0Atlas) : Lower true (roots s0Atlas) (target s0Atlas) 6 := by
  have ready : Ready s0Atlas (asRow s0Pos) (asRow s0Neg) := by
    refine ⟨?_,?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · exact fun p hp => (List.not_mem_nil (show p ∈ ([] : List BoundPool) from hp)).elim
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 1 zero, 4, 6),(inputs.getD 2 zero, 2, 6),(inputs.getD 3 zero, 18, 26),(inputs.getD 4 zero, 10, 26),(inputs.getD 5 zero, 10, 42)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds1 (cert : Complete s1Atlas) : Lower true (roots s1Atlas) (target s1Atlas) 6 := by
  have ready : Ready s1Atlas (asRow s1Pos) (asRow s1Neg) := by
    refine ⟨?_,?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · exact fun p hp => (List.not_mem_nil (show p ∈ ([] : List BoundPool) from hp)).elim
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 17, 25),(inputs.getD 4 zero, 9, 25),(inputs.getD 5 zero, 9, 41)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds2 (cert : Complete s2Atlas) : Lower true (roots s2Atlas) (target s2Atlas) 8 := by
  have ready : Ready s2Atlas (asRow s2Pos) (asRow s2Neg) := by
    refine ⟨?_,?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · exact fun p hp => (List.not_mem_nil (show p ∈ ([] : List BoundPool) from hp)).elim
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 10, 11),(inputs.getD 1 zero, 9, 11),(inputs.getD 3 zero, 3, 11),(inputs.getD 4 zero, 9, 25),(inputs.getD 5 zero, 9, 41)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds3 (cert : Complete s3Atlas) : Lower true (roots s3Atlas) (target s3Atlas) 4 := by
  have ready : Ready s3Atlas (asRow s3Pos) (asRow s3Neg) := by
    refine ⟨?_,?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · exact fun p hp => (List.not_mem_nil (show p ∈ ([] : List BoundPool) from hp)).elim
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 1 zero, 4, 6),(inputs.getD 2 zero, 1, 5),(inputs.getD 4 zero, 33, 49),(inputs.getD 5 zero, 17, 49)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds4 (cert : Complete s4Atlas) : Lower true (roots s4Atlas) (target s4Atlas) 6 := by
  have ready : Ready s4Atlas (asRow s4Pos) (asRow s4Neg) := by
    refine ⟨?_,?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · exact fun p hp => (List.not_mem_nil (show p ∈ ([] : List BoundPool) from hp)).elim
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 1 zero, 4, 6),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 3, 11),(inputs.getD 5 zero, 9, 41)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds5 (cert : Complete s5Atlas) : Lower true (roots s5Atlas) (target s5Atlas) 6 := by
  have ready : Ready s5Atlas (asRow s5Pos) (asRow s5Neg) := by
    refine ⟨?_,?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · exact fun p hp => (List.not_mem_nil (show p ∈ ([] : List BoundPool) from hp)).elim
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 1 zero, 4, 6),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 3, 11),(inputs.getD 4 zero, 9, 25)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem boundq1 (cert : Complete q1Atlas) : Lower true (roots q1Atlas) (target q1Atlas) 6 := by
  have ready : Ready q1Atlas (asRow q1Pos) (asRow q1Neg) := by
    refine ⟨?_,?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · exact fun p hp => (List.not_mem_nil (show p ∈ ([] : List BoundPool) from hp)).elim
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 1 zero, 8, 10),(inputs.getD 2 zero, 0, 4),(inputs.getD 3 zero, 2, 10),(inputs.getD 4 zero, 8, 24),(inputs.getD 5 zero, 8, 40)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem boundq3 (cert : Complete q3Atlas) : Lower true (roots q3Atlas) (target q3Atlas) 6 := by
  have ready : Ready q3Atlas (asRow q3Pos) (asRow q3Neg) := by
    refine ⟨?_,?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · exact fun p hp => (List.not_mem_nil (show p ∈ ([] : List BoundPool) from hp)).elim
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 8, 9),(inputs.getD 2 zero, 0, 4),(inputs.getD 3 zero, 1, 9),(inputs.getD 4 zero, 8, 24),(inputs.getD 5 zero, 8, 40)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem boundgb (cert : Complete gbAtlas) (ss : ∀ v : Fin 6, Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD v.val zero)) (SBf v.val)) (pv : ∀ p ∈ apools gbAtlas, ValidPool true (roots gbAtlas) (target gbAtlas) p) : Lower true (roots gbAtlas) (target gbAtlas) 9 := by
  have ready : Ready gbAtlas (asRow gbPos) (asRow gbNeg) := by
    refine ⟨?_,?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · exact pv
    · intro k i _ _; exact ss ⟨min ((tip gbAtlas k i % 8)-1) 5,by omega⟩
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 1 zero, 4, 6),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 3, 11),(inputs.getD 4 zero, 9, 25),(inputs.getD 5 zero, 9, 41)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
def fullRoots : List Sig := [inputs.getD 0 zero,inputs.getD 1 zero,inputs.getD 2 zero,inputs.getD 3 zero,inputs.getD 4 zero,inputs.getD 5 zero]
def fullWord : Sig := (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 12513954024 1000000000000000000) 241276251141613315) 1000000000000000000) 251980778917824650) 1000000000000000000) 49410325585377859) 1000000000000000000) 652433850447793231) 1000000000000000000) 138821406863724810) 1000000000000000000) 885630313963997075) 1000000000000000000) 864066225116523800) 1000000000000000000) 339470567197436128))
theorem fullBound (certs0 : Complete s0Atlas) (certs1 : Complete s1Atlas) (certs2 : Complete s2Atlas) (certs3 : Complete s3Atlas) (certs4 : Complete s4Atlas) (certs5 : Complete s5Atlas) (certq1 : Complete q1Atlas) (certq3 : Complete q3Atlas) (certgb : Complete gbAtlas) : Lower true fullRoots fullWord 9 := by
  have s0 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 0 zero)) (SBf 0) :=
    slice_correct (ms:=fixRows 1 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds0 certs0)
  have s1 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 1 zero)) (SBf 1) :=
    slice_correct (ms:=fixRows 2 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds1 certs1)
  have s2 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 2 zero)) (SBf 2) :=
    slice_correct (ms:=fixRows 4 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds2 certs2)
  have s3 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 3 zero)) (SBf 3) :=
    slice_correct (ms:=fixRows 8 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds3 certs3)
  have s4 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 4 zero)) (SBf 4) :=
    slice_correct (ms:=fixRows 16 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds4 certs4)
  have s5 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 5 zero)) (SBf 5) :=
    slice_correct (ms:=fixRows 32 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds5 certs5)
  have allCuts : ∀ v : Fin 6, Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD v.val zero)) (SBf v.val) := by
    intro v
    fin_cases v
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
  have q0 : Slice true (roots gbAtlas) (target gbAtlas) ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4469269309 1000000000000000000) 980865699858008332) 1000000000000000000) 735282042493121940) 1000000000000000000) 197464459241187147) 1000000000000000000) 907254676691182325) 1000000000000000000) 600624766055634475) 1000000000000000000) 896677286062162016) 1000000000000000000) 951251294270648856) 1000000000000000000) 648811216335361365)) : Sig) 6 :=
    slice_correct (ms:=fixRows 1 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds0 certs0)
  have q1 : Slice true (roots gbAtlas) (target gbAtlas) ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 8938538619 1000000000000000000) 961731399716016665) 1000000000000000000) 470564084986243880) 1000000000000000000) 394928918482374295) 1000000000000000000) 814509353382364651) 1000000000000000000) 201249532111268951) 1000000000000000000) 793354572124324033) 1000000000000000000) 902502588541297713) 1000000000000000000) 297622432670722730)) : Sig) 6 :=
    slice_correct (ms:=fixRows 0 1) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (boundq1 certq1)
  have q2 : Slice true (roots gbAtlas) (target gbAtlas) ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 2681561585 1000000000000000000) 988519419914804999) 1000000000000000000) 641169225495873164) 1000000000000000000) 118478675544712288) 1000000000000000000) 744352806014709395) 1000000000000000000) 360374859633380685) 1000000000000000000) 538006371637297210) 1000000000000000000) 170750776562389313) 1000000000000000000) 989286729801216819)) : Sig) 6 :=
    slice_correct (ms:=fixRows 2 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds1 certs1)
  have q3 : Slice true (roots gbAtlas) (target gbAtlas) ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 10726246343 1000000000000000000) 954077679659219998) 1000000000000000000) 564676901983492656) 1000000000000000000) 473914702178849154) 1000000000000000000) 977411224058837581) 1000000000000000000) 441499438533522742) 1000000000000000000) 152025486549188840) 1000000000000000000) 683003106249557255) 1000000000000000000) 957146919204867276)) : Sig) 6 :=
    slice_correct (ms:=fixRows 0 2) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (boundq3 certq3)
  have q4 : Slice true (roots gbAtlas) (target gbAtlas) ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 788694584 1000000000000000000) 114270417622001470) 1000000000000000000) 482696831028197989) 1000000000000000000) 446611375160209496) 1000000000000000000) 689515531180796880) 1000000000000000000) 988345546950994319) 1000000000000000000) 275884226952146238) 1000000000000000000) 285514934283055680) 1000000000000000000) 585084332294475535)) : Sig) 8 :=
    slice_correct (ms:=fixRows 4 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds2 certs2)
  have pv : ∀ p ∈ apools gbAtlas, ValidPool true (roots gbAtlas) (target gbAtlas) p :=
    List.forall_iff_forall_mem.1 (show List.Forall (fun p => ValidPool true (roots gbAtlas) (target gbAtlas) p) gbPools from ⟨build_valid q0 [] rfl, build_valid q1 [] rfl, build_valid q2 [] rfl, build_valid q3 [] rfl, build_valid q4 [] rfl⟩)
  have low := boundgb certgb allCuts pv
  have lift := lift_ok (u:=true) (ms:=fixRows 0 0) (raw:=fullRoots) (T:=fullWord) (xs:=[]) (by decide +kernel) (proper_of _ (by decide +kernel)) (proper_of _ (by decide +kernel)) low
  have hc : ((([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card) = 0 := by decide +kernel
  rw [hc] at lift
  exact lift
def posted (x : Fin 6 → Bool) : Bool := Nat.testBit (4008636128 * 2 ^ 32 + 4007717088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def sample6 (r : Row) (i : Fin 6) := bit r (fullRoots.getD i.val zero)
theorem table6 : ∀ r, posted (sample6 r) = bit r fullWord := by decide +kernel
theorem raw6 : List.ofFn (fun i : Fin 6 => fullRoots.getD i.val zero) = fullRoots := by decide +kernel
theorem eval6 (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = posted x) : (execute gs fullRoots).getD o zero=fullWord := by
  apply bit_ext
  intro r
  have e : List.ofFn (sample6 r) = fullRoots.map (bit r) := by rw [←raw6,List.map_ofFn]; rfl
  rw [←bRead,exeBits gs r fullRoots (fun g hg => (legal g hg).1),←e]
  exact (h (sample6 r)).trans (table6 r)
theorem binaryLower (low : Lower true fullRoots fullWord 9)
    (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x)=posted x) : 9 ≤ gs.countP (fun g => !isNot g) := by
  have pg : proper fullWord := proper_of _ (by decide +kernel)
  have out := getRep (u:=true) (execute gs fullRoots) o
  rw [eval6 gs o legal h] at out
  unfold PEqualNP.Outside.L_meta_123138.Source.Model.Repr at out
  rw [nrm_id (by decide +kernel : bit 0 fullWord=false)] at out
  obtain ⟨k,S,hk,run,sub⟩ := extractPlan gs fullRoots legal (by simp) pg (out.resolve_right (fun h => h pg))
  rw [nrm_map (by decide +kernel : fullRoots.all plainWord=true)] at sub
  have rr := list_run run S.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have supplied : supply true (fullRoots.map observe) (S.toList.map observe) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q,B,hr,hit,hq⟩ := contraction (observe_proper pg) rr _ Reach.start supplied
  have bound := low q B hr hit
  omega

def mono : List Gate := [⟨.and,[4,5]⟩,⟨.and,[0,1]⟩,⟨.or,[0,1]⟩,⟨.or,[5,7]⟩,⟨.or,[2,3]⟩,⟨.or,[6,10]⟩,⟨.and,[8,11]⟩,⟨.or,[2,4]⟩,⟨.or,[9,13]⟩,⟨.and,[12,14]⟩]
theorem monoShape : ∀ g ∈ mono, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [mono, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem monoEval : ∀ x, Circuit.eval ⟨mono,15⟩ (List.ofFn x) = posted x := by decide +kernel
theorem solve (low : Lower true fullRoots fullWord 9) : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008636128 * 2 ^ 32 + 4007717088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008636128 * 2 ^ 32 + 4007717088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  obtain ⟨⟨gs, o⟩, legal, hsize, correct⟩ := hs
  by_cases clean : ∀ g ∈ gs, g.op ≠ GateOp.not
  · refine ⟨⟨gs, o⟩, ?_, hsize, correct⟩
    intro g hg
    obtain ⟨op, len⟩ := legal g hg
    refine ⟨?_, len⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op ⊢
    exact op.elim Or.inl (fun h => Or.inr (h.resolve_right (clean g hg)))
  · push Not at clean
    obtain ⟨a, ha, hop⟩ := clean
    have lo := binaryLower low gs o legal (fun x => correct x)
    have less : gs.countP (fun g => !isNot g) < gs.length := by
      by_contra! bad
      have e := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length bad) a ha
      simp [isNot, hop] at e
    refine ⟨⟨mono, 15⟩, monoShape, ?_, fun x => monoEval x⟩
    change mono.length ≤ s
    have hm : mono.length = 10 := rfl
    change gs.length ≤ s at hsize
    omega
end PEqualNP.Outside.L_meta_123138.Source

namespace PEqualNP.Outside.L_meta_123138.Source
open PEqualNP.Outside.L_meta_123138.Source in
theorem result : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008636128 * 2 ^ 32 + 4007717088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008636128 * 2 ^ 32 + 4007717088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  solve (fullBound alls0 alls1 alls2 alls3 alls4 alls5 allq1 allq3 allgb)
end PEqualNP.Outside.L_meta_123138.Source

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_123138.Transport

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem len_wires (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    change (wiresFrom gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

theorem read_snoc_ne {α : Type} (L : List α) (a d : α) (j : Nat) (h : j ≠ L.length) :
    (L ++ [a]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem read_snoc_eq {α : Type} (L : List α) (a d : α) :
    (L ++ [a]).getD L.length d = a := by simp

theorem read_input {n j : Nat} (values : Fin n → Bool) (h : j < n) :
    (List.ofFn values).getD j false = values ⟨j,h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

def ld_dualGate (W : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.and =>
      if g.inputs.all (fun i => decide (i < W)) then ⟨GateOp.or, g.inputs⟩
      else ⟨GateOp.and, []⟩
  | GateOp.or => ⟨GateOp.and, g.inputs.filter (fun i => decide (i < W))⟩
  | GateOp.not =>
      match g.inputs with
      | [] => ⟨GateOp.or, []⟩
      | i :: _ => if i < W then ⟨GateOp.not, [i]⟩ else ⟨GateOp.or, []⟩
  | _ => g

def ld_dualFrom : ℕ → List Gate → List Gate
  | _, [] => []
  | W, g :: gs => ld_dualGate W g :: ld_dualFrom (W + 1) gs

def ld_dual (n : ℕ) (gs : List Gate) : List Gate := ld_dualFrom n gs

theorem ld_length_dualFrom : ∀ (gs : List Gate) (W : ℕ), (ld_dualFrom W gs).length = gs.length
  | [], _ => rfl
  | _ :: gs, W => by simp [ld_dualFrom, ld_length_dualFrom gs (W + 1)]

theorem ld_dualGate_ok (W : ℕ) (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ((ld_dualGate W g).op = GateOp.and ∨ (ld_dualGate W g).op = GateOp.or) ∧
      (ld_dualGate W g).inputs.length ≤ 2 := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hl⟩ := hg
  simp only at hop hl
  rcases hop with rfl | rfl
  · simp only [ld_dualGate]
    split_ifs <;> simp [hl]
  · simp only [ld_dualGate]
    exact ⟨by simp, le_trans (List.length_filter_le _ _) hl⟩

theorem ld_dualFrom_ok : ∀ (gs : List Gate) (W : ℕ),
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
    ∀ g ∈ ld_dualFrom W gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2
  | [], _, _ => by simp [ld_dualFrom]
  | g :: gs, W, h => by
    intro g' hg'
    simp only [ld_dualFrom, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact ld_dualGate_ok W g (h g (by simp))
    · exact ld_dualFrom_ok gs (W + 1) (fun g'' hg'' => h g'' (by simp [hg''])) g' hg'

theorem ld_and_present (W : ℕ) (w v : List Bool)
    (hv : ∀ i < W, v.getD i false = !w.getD i false) :
    ∀ ins : List ℕ, ins.all (fun i => decide (i < W)) = true →
      (ins.map fun i => v.getD i false).any id = !(ins.map fun i => w.getD i false).all id
  | [], _ => rfl
  | i :: ins, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := ld_and_present W w v hv ins h.2
    simp only [List.map_cons, List.any_cons, List.all_cons, id] at ih ⊢
    rw [hv i h.1, ih]
    cases w.getD i false <;> simp

theorem ld_and_missing (W : ℕ) (w : List Bool) (hw : w.length = W) :
    ∀ ins : List ℕ, ins.all (fun i => decide (i < W)) = false →
      (ins.map fun i => w.getD i false).all id = false
  | [], h => by simp at h
  | i :: ins, h => by
    simp only [List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at h
    simp only [List.map_cons, List.all_cons, id, Bool.and_eq_false_iff]
    rcases h with h | h
    · left; rw [List.getD_eq_default _ _ (by omega)]
    · right; exact ld_and_missing W w hw ins h

theorem ld_or_dual (W : ℕ) (w v : List Bool) (hw : w.length = W)
    (hv : ∀ i < W, v.getD i false = !w.getD i false) :
    ∀ ins : List ℕ,
      ((ins.filter fun i => decide (i < W)).map fun i => v.getD i false).all id
        = !(ins.map fun i => w.getD i false).any id
  | [] => rfl
  | i :: ins => by
    have ih := ld_or_dual W w v hw hv ins
    by_cases hi : i < W
    · simp only [List.filter_cons, hi, decide_true, if_true, List.map_cons, List.all_cons,
        List.any_cons, id] at ih ⊢
      rw [hv i hi, ih]
      cases w.getD i false <;> simp
    · simp only [List.filter_cons, hi, decide_false, Bool.false_eq_true, if_false,
        List.map_cons, List.any_cons, id] at ih ⊢
      rw [ih, List.getD_eq_default _ _ (by omega)]
      simp

theorem ld_dualGate_eval (W : ℕ) (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (w v : List Bool) (hw : w.length = W)
    (hv : ∀ i < W, v.getD i false = !w.getD i false) :
    (ld_dualGate W g).op.eval ((ld_dualGate W g).inputs.map fun i => v.getD i false)
      = !(g.op.eval (g.inputs.map fun i => w.getD i false)) := by
  obtain ⟨op, ins⟩ := g
  simp only at hop
  rcases hop with rfl | rfl | rfl
  · simp only [ld_dualGate]
    by_cases ha : ins.all (fun i => decide (i < W)) = true
    · rw [if_pos ha]
      exact ld_and_present W w v hv ins ha
    · rw [if_neg ha]
      have ha' : ins.all (fun i => decide (i < W)) = false := by simpa using ha
      simp only [GateOp.eval]
      rw [ld_and_missing W w hw ins ha']
      rfl
  · simp only [ld_dualGate, GateOp.eval]
    exact ld_or_dual W w v hw hv ins

  · cases ins with
    | nil => rfl
    | cons i rest =>
      by_cases hi : i < W
      · simpa [ld_dualGate, hi, GateOp.eval] using hv i hi
      · have miss : w.getD i false = false := List.getD_eq_default _ _ (by omega)
        simpa [ld_dualGate, hi, GateOp.eval] using miss

theorem ld_wires_dual : ∀ (gs : List Gate) (W : ℕ) (w v : List Bool),
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) →
    w.length = W → v.length = W → (∀ i < W, v.getD i false = !w.getD i false) →
    ∀ i < W + gs.length,
      (wiresFrom (ld_dualFrom W gs) v).getD i false = !(wiresFrom gs w).getD i false
  | [], W, w, v, _, _, _, hv => by
    intro i hi
    simpa [ld_dualFrom, wiresFrom] using hv i (by simpa using hi)
  | g :: gs, W, w, v, hop, hw, hvl, hv => by
    intro i hi
    have e1 : wiresFrom (ld_dualFrom W (g :: gs)) v
        = wiresFrom (ld_dualFrom (W + 1) gs)
            (v ++ [(ld_dualGate W g).op.eval
              ((ld_dualGate W g).inputs.map fun i => v.getD i false)]) := rfl
    have e2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [e1, e2]
    refine ld_wires_dual gs (W + 1) _ _ (fun g' hg' => hop g' (by simp [hg']))
      (by simp [hw]) (by simp [hvl]) ?_ i (by simp at hi; omega)
    intro j hj
    rw [ld_dualGate_eval W g (hop g (by simp)) w v hw hv]
    by_cases hjW : j < W
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      exact hv j hjW
    · have hj' : j = W := by omega
      subst hj'
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      simp [hw, hvl]

def legal (negations : Bool) (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ (negations = true ∧ g.op = .not)) ∧ g.inputs.length ≤ 2

theorem fan_legal (C : Circuit) : FanInTwo C ↔ ∀ g ∈ C.gates, legal true g := by
  simp [FanInTwo, legal]

theorem mono_legal (C : Circuit) : Monotone2 C ↔ ∀ g ∈ C.gates, legal false g := by
  simp [Monotone2, legal]

theorem dualGate_legal (allow : Bool) (W : Nat) (g : Gate) (h : legal allow g) :
    legal allow (ld_dualGate W g) := by
  rcases g with ⟨op, ins⟩
  obtain ⟨hop, hlen⟩ := h
  change op = .and ∨ op = .or ∨ (allow = true ∧ op = .not) at hop
  rcases hop with rfl | rfl | ⟨ha,rfl⟩
  · simp only [ld_dualGate]; split_ifs <;> simp [legal, hlen]
  · exact ⟨Or.inl rfl, (List.length_filter_le _ _).trans hlen⟩
  · cases ins with
    | nil => simp [legal, ld_dualGate]
    | cons i is =>
      by_cases hi : i < W <;> simp [legal, ld_dualGate, ha, hi]

theorem dualFrom_legal (allow : Bool) (gs : List Gate) (W : Nat)
    (h : ∀ g ∈ gs, legal allow g) : ∀ g ∈ ld_dualFrom W gs, legal allow g := by
  induction gs generalizing W with
  | nil => simp [ld_dualFrom]
  | cons g rest ih =>
    intro h' hg'
    simp only [ld_dualFrom, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact dualGate_legal allow W g (h g List.mem_cons_self)
    · exact ih (W+1) (fun u hu => h u (List.mem_cons_of_mem _ hu)) h' hg'

def flip (n : Nat) (C : Circuit) : Circuit := ⟨ld_dualFrom n C.gates, C.output⟩

theorem flip_size (n : Nat) (C : Circuit) : (flip n C).size = C.size := by
  exact ld_length_dualFrom C.gates n

theorem flip_eval {n : Nat} {C : Circuit} {allow : Bool} (h : ∀ g ∈ C.gates, legal allow g)
    (output : C.output < n + C.size) (x : Fin n → Bool) :
    (flip n C).eval (List.ofFn x) = !(C.eval (List.ofFn fun i => !x i)) := by
  apply ld_wires_dual C.gates n _ _ (fun g hg =>
    (h g hg).1.imp_right (fun k => k.imp_right And.right)) (by simp) (by simp) ?_ C.output output
  intro j hj
  rw [read_input _ hj, read_input _ hj, Bool.not_not]

def newIndex {n : Nat} (p : Fin n ≃ Fin n) (w : Nat) : Nat :=
  if h : w < n then (p ⟨w,h⟩).val else w

theorem newIndex_below {n W w : Nat} (p : Fin n ≃ Fin n) (hn : n ≤ W) (hw : w < W) :
    newIndex p w < W := by
  unfold newIndex
  split
  · exact lt_of_lt_of_le (Fin.isLt _) hn
  · exact hw

def renameGate {n : Nat} (p : Fin n ≃ Fin n) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (newIndex p)⟩

def rename {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) : Circuit :=
  ⟨C.gates.map (renameGate p), newIndex p C.output⟩

theorem rename_size {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) :
    (rename p C).size = C.size := by simp [rename, Circuit.size]

theorem rename_legal {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) (b : Bool)
    (h : ∀ g ∈ C.gates, legal b g) : ∀ g ∈ (rename p C).gates, legal b g := by
  intro u hu
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
  simpa [legal, renameGate] using h g hg

theorem rename_wires {n : Nat} (p : Fin n ≃ Fin n) (gs : List Gate)
    (u v : List Bool) (hlen : u.length = v.length) (hmin : n ≤ u.length)
    (hread : ∀ w, v.getD (newIndex p w) false = u.getD w false) :
    ∀ w, (wiresFrom (gs.map (renameGate p)) v).getD (newIndex p w) false =
      (wiresFrom gs u).getD w false := by
  induction gs generalizing u v with
  | nil => exact hread
  | cons g gs ih =>
    let e := g.op.eval (g.inputs.map fun w => u.getD w false)
    let e' := (renameGate p g).op.eval ((renameGate p g).inputs.map fun w => v.getD w false)
    have same : e' = e := by
      simp only [e, e', renameGate, List.map_map, Function.comp_def, hread]
    change ∀ w, (wiresFrom (gs.map (renameGate p)) (v ++ [e'])).getD (newIndex p w) false =
      (wiresFrom gs (u ++ [e])).getD w false
    rw [same]
    apply ih (u ++ [e]) (v ++ [e]) (by simp [hlen]) (by simp; omega)
    intro w
    by_cases on : w = u.length
    · subst w
      have fix : newIndex p u.length = v.length := by
        rw [newIndex, dif_neg (by omega), hlen]
      rw [fix, read_snoc_eq, read_snoc_eq]
    · have off : newIndex p w ≠ v.length := by
        by_cases hr : w < u.length
        · have := newIndex_below p hmin hr
          omega
        · have high : n ≤ w := by omega
          simp only [newIndex, show ¬w < n by omega, dite_false, ← hlen]
          exact on
      rw [read_snoc_ne _ _ _ _ off, read_snoc_ne _ _ _ _ on, hread]

theorem rename_eval {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) (x : Fin n → Bool) :
    (rename p C).eval (List.ofFn x) = C.eval (List.ofFn fun i => x (p i)) := by
  apply rename_wires p C.gates _ _ (by simp) (by simp) ?_ C.output
  intro w
  by_cases good : w < n
  · have hh : newIndex p w = (p ⟨w,good⟩).val := by simp [newIndex, good]
    rw [hh, read_input _ (Fin.isLt (p ⟨w,good⟩)), read_input _ good]
  · have hh : newIndex p w = w := by simp [newIndex, good]
    rw [hh, List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem transferRename {n : Nat} (p : Fin n ≃ Fin n) (f g : (Fin n → Bool) → Bool)
    (rule : ∀ x, f x = g (fun i => x (p i)))
    (base : ∀ s : Nat, HasCircuitSize n g s → ∃ C : Circuit,
      Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = g x)
    (s : Nat) (h : HasCircuitSize n f s) : ∃ C : Circuit,
      Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨C, fan, small, value⟩ := h
  have translated : HasCircuitSize n g s := by
    refine ⟨rename p.symm C, (fan_legal _).mpr (rename_legal p.symm C true ((fan_legal C).mp fan)), ?_, ?_⟩
    · simpa only [rename_size] using small
    · intro x
      rw [rename_eval, value, rule]
      simp
  obtain ⟨D, mono, smallD, valueD⟩ := base s translated
  refine ⟨rename p D, (mono_legal _).mpr (rename_legal p D false ((mono_legal D).mp mono)), ?_, ?_⟩
  · simpa only [rename_size] using smallD
  · intro x
    rw [rename_eval, valueD, rule]

theorem valid_output {n : Nat} {C : Circuit} (x : Fin n → Bool)
    (yes : C.eval (List.ofFn x) = true) : C.output < n + C.size := by
  by_contra! h
  change (wiresFrom C.gates (List.ofFn x)).getD C.output false = true at yes
  have hlength : (wiresFrom C.gates (List.ofFn x)).length ≤ C.output := by
    rw [len_wires]
    simpa [Circuit.size] using h
  rw [List.getD_eq_default _ _ hlength] at yes
  contradiction

def moveDual {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) : Circuit := rename p (flip n C)

theorem move_size {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) :
    (moveDual p C).size = C.size := by rw [moveDual, rename_size, flip_size]

theorem move_legal {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) (allow : Bool)
    (h : ∀ g ∈ C.gates, legal allow g) : ∀ g ∈ (moveDual p C).gates, legal allow g :=
  rename_legal p _ allow (dualFrom_legal allow C.gates n h)

theorem move_eval {n : Nat} (p : Fin n ≃ Fin n) (C : Circuit) (allow : Bool)
    (h : ∀ g ∈ C.gates, legal allow g) (bound : C.output < n + C.size) (x : Fin n → Bool) :
    (moveDual p C).eval (List.ofFn x) = !C.eval (List.ofFn fun i => !x (p i)) := by
  rw [moveDual, rename_eval, flip_eval h bound]

theorem transfer {n : Nat} (p : Fin n ≃ Fin n) (f g : (Fin n → Bool) → Bool)
    (rule : ∀ x, f x = !(g fun i => !x (p i)))
    (hasF : f (fun _ => true) = true) (hasG : g (fun _ => true) = true)
    (base : ∀ (s : Nat), HasCircuitSize n g s → ∃ C : Circuit,
      Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = g x)
    (s : Nat) (h : HasCircuitSize n f s) : ∃ C : Circuit,
      Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨C, fan, small, value⟩ := h
  have original := valid_output (fun _ => true) ((value _).trans hasF)
  have translated : HasCircuitSize n g s := by
    refine ⟨moveDual p.symm C, (fan_legal _).mpr (move_legal p.symm C true ((fan_legal C).mp fan)), ?_, ?_⟩
    · simpa only [move_size] using small
    · intro x
      rw [move_eval p.symm C true ((fan_legal C).mp fan) original]
      rw [value, rule]
      simp
  obtain ⟨D, mono, smallD, valueD⟩ := base s translated
  have output := valid_output (fun _ => true) ((valueD _).trans hasG)
  refine ⟨moveDual p D, (mono_legal _).mpr (move_legal p D false ((mono_legal D).mp mono)), ?_, ?_⟩
  · simpa only [move_size] using smallD
  · intro x
    rw [move_eval p D false ((mono_legal D).mp mono) output, valueD, rule]

end PEqualNP.Outside.L_meta_123138.Transport

namespace PEqualNP.Outside.L_meta_123138.Relation
def targetTable := fun x : Fin 6 → Bool => Nat.testBit (3941132992 * 2 ^ 32 + 3938500800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def sourceTable := fun x : Fin 6 → Bool => Nat.testBit (4008636128 * 2 ^ 32 + 4007717088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def order : Fin 6 → Fin 6 := ![1, 2, 0, 3, 4, 5]
theorem order_bijective : Function.Bijective order := by
  constructor
  · change ∀ a b : Fin 6, order a = order b → a = b
    decide +kernel
  · change ∀ b : Fin 6, ∃ a : Fin 6, order a = b
    decide +kernel
noncomputable def perm : Fin 6 ≃ Fin 6 := Equiv.ofBijective order order_bijective
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem agrees : ∀ x, targetTable x = !(sourceTable fun i => !x (perm i)) := by
  change ∀ x, targetTable x = !(sourceTable fun i => !x (order i))
  decide +kernel
end PEqualNP.Outside.L_meta_123138.Relation

open PEqualNP.Outside.L_meta_123138.Relation in
theorem PEqualNP.Outside.L_meta_123138 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132992 * 2 ^ 32 + 3938500800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132992 * 2 ^ 32 + 3938500800) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  exact PEqualNP.Outside.L_meta_123138.Transport.transfer perm targetTable sourceTable agrees (by decide) (by decide) PEqualNP.Outside.L_meta_123138.Source.result s h
