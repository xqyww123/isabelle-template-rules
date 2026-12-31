(*  Title:      concept_functions.ML

What the package asks of concept, which is loaded after it.
*)

signature CONCEPT_FUNCTIONS =
sig
  (*indexed_facts: at the facts that a context indexes.
    post_processing: for an instance the morphism that is applied to it and to the values of its
      attribute list; the tags of Rule_Cases on the theorem are kept in step.
    fitting: for a part of a template argument the rules whose first premise it fits, in the same
      order at each call; an error that it raises is not caught.
    block_of: the kind and the name of the block of a concept in which the context lies, the same at
      every opening and in every theory, and known before a fact of the block is noted: the first walk
      in a context reads what the theory has recorded for the block, and no later one does.
    open_block: that block opened on a theory, as "context ... begin" opens it.
    Who provides the record gives Template_Completion.complete_at_begin to Theory.at_begin behind
    its own functions there: the package's own registration does nothing where the record is*)
  type functions =
   {indexed_facts: thm list -> Proof.context -> Proof.context,
    post_processing: Proof.context -> thm -> morphism,
    fitting: Proof.context -> thm -> thm list,
    block_of: Proof.context -> (string * string) option,
    open_block: string * string -> theory -> local_theory}
  (*NONE: the theory does not import concept, or this Isabelle has no dynamic dispatcher*)
  val lookup: theory -> functions option
end;

structure Concept_Functions: CONCEPT_FUNCTIONS =
struct

type functions =
 {indexed_facts: thm list -> Proof.context -> Proof.context,
  post_processing: Proof.context -> thm -> morphism,
  fitting: Proof.context -> thm -> thm list,
  block_of: Proof.context -> (string * string) option,
  open_block: string * string -> theory -> local_theory};

val lookup =
  @{optional_feature Concept.template_rules ::
    \<open>{indexed_facts: thm list -> Proof.context -> Proof.context,
      post_processing: Proof.context -> thm -> morphism,
      fitting: Proof.context -> thm -> thm list,
      block_of: Proof.context -> (string * string) option,
      open_block: string * string -> theory -> local_theory}\<close>};

end;
