//! One link for the integration suite. Keep subprocess tests in their
//! own binary so exact child invocations still exercise the right case.
mod common;
mod corrupt;
mod crash;
mod deferred;
mod differential;
mod indexes;
mod keyed;
mod keys;
mod memory;
mod pages;
mod prepared;
mod ranked_groups;
mod sim;
mod statements;
mod sum_family;
mod unique_build;
