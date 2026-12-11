//! Strongly connected definition groups, ordered with prerequisites first.
use std::collections::{HashMap, HashSet};

pub fn dependency_groups(edges: &HashMap<String, HashSet<String>>) -> Vec<Vec<String>> {
    let mut names: Vec<_> = edges.keys().collect();
    names.sort_unstable();
    let indices: HashMap<_, _> = names
        .iter()
        .enumerate()
        .map(|(i, n)| (n.as_str(), i))
        .collect();
    let mut graph = vec![Vec::new(); names.len()];
    let mut reverse = vec![Vec::new(); names.len()];
    for (i, name) in names.iter().enumerate() {
        for dep in &edges[*name] {
            if let Some(&j) = indices.get(dep.as_str()) {
                graph[i].push(j);
                reverse[j].push(i);
            }
        }
        graph[i].sort_unstable();
    }
    let mut seen = vec![false; names.len()];
    let mut order = Vec::new();
    for start in 0..names.len() {
        let mut stack = vec![(start, false)];
        while let Some((i, finished)) = stack.pop() {
            if finished {
                order.push(i);
            } else if !std::mem::replace(&mut seen[i], true) {
                stack.push((i, true));
                stack.extend(graph[i].iter().rev().map(|&j| (j, false)));
            }
        }
    }
    let mut groups = Vec::new();
    seen.fill(false);
    for start in order.into_iter().rev() {
        if seen[start] {
            continue;
        }
        let mut group = Vec::new();
        let mut stack = vec![start];
        while let Some(i) = stack.pop() {
            if !std::mem::replace(&mut seen[i], true) {
                group.push(names[i].clone());
                stack.extend(&reverse[i]);
            }
        }
        group.sort_unstable();
        groups.push(group);
    }
    groups.reverse();
    groups
}
